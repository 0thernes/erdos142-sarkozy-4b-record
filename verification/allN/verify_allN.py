"""Independent all-N proof candidate replay. Supply the pinned base and an exported actual interval file.
No third-party generator or raw schedule is redistributed by this script.
"""
from pathlib import Path
import argparse,hashlib,json,shutil,subprocess,sys,tempfile
from copy import deepcopy
from exact_budget import read_inputs,verify
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BASE_SHA='96c0fba19c2a8ddbb7ec1f927d2849bd400092acef815f4783aa675fe08817a0'
REF_RAW='7b85c5aceef474571cbe40732413b54f5941e5576f238a793c583dba657e1d3e'
REF_HIST='0530662a5b91abce284569e6288a722ed460bba16fcfce9247cb59e5c5440f09'

def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()

def req(x,msg):
    if not x: raise ValueError(msg)

def run(args):
    req(sys.flags.optimize==0,'do not use -O')
    base=args.base.resolve(); raw=args.intervals.resolve(); req(sha(base)==BASE_SHA,'wrong base schedule')
    req(raw.stat().st_size==16+16*3645**2,'wrong interval file length')
    rawsha=sha(raw)
    if args.reference: req(rawsha==REF_RAW,'not the pinned reference interval witness')
    with tempfile.TemporaryDirectory(prefix='sarkozy-allN-') as td:
        d=Path(td); shutil.copyfile(base,d/'q437_base_opt.txt')
        for name in ('base437_verify','doubled437_verify'):
            subprocess.run([args.compiler,'-std=c++20','-O3',*(['-static'] if sys.platform=='win32' else []),'-o',str(d/(name+'.exe')),str(HERE/(name+'.cpp'))],check=True,timeout=60)
        def geometry(cmd,report):
            p=subprocess.run(cmd,check=True,timeout=180,capture_output=True,text=True)
            j=json.loads(p.stdout); report.write_text(json.dumps(j,indent=2)+'\n',encoding='utf8'); return j
        gbase=geometry([str(d/'base437_verify.exe'),str(base)],d/'base437_results.json')
        hist=d/'independent-chords.txt'
        gd=geometry([str(d/'doubled437_verify.exe'),str(base),str(raw),str(hist)],d/'doubled437_results.json')
        if args.reference: req(sha(hist)==REF_HIST,'reference independent histogram mismatch')
        shutil.copyfile(HERE/'sweep215.py',d/'sweep215.py')
        subprocess.run([sys.executable,'-B',str(d/'sweep215.py'),str(ROOT)],check=True,timeout=300)
        inp=read_inputs(ROOT,d);cert=json.loads((HERE/'refined_candidate.json').read_text(encoding='utf8'))
        lines=hist.read_text(encoding='utf8').splitlines(); span=int(lines[0]); rows=[tuple(map(int,l.split())) for l in lines[1:]]
        req(gd['records']==3645**2 and gd['span']==span and gd['histogram_bins']==len(rows),'geometry/histogram mismatch')
        result=verify(ROOT,d,cert,inp,(span,rows))
        bad=deepcopy(cert);bad['alpha'][0]+=bad['alpha'][1]//10**8
        try: verify(ROOT,d,bad,inp,(span,rows))
        except (ValueError,AssertionError): pass
        else: raise AssertionError('unsupported raised rate accepted')
        corrupted=rows.copy();lo,hi,count,ex=corrupted[0];corrupted[0]=(lo,hi,count+1,ex)
        try:verify(ROOT,d,cert,inp,(span,corrupted))
        except AssertionError: pass
        else:raise AssertionError('incorrect histogram multiplicity accepted')
        if args.reference:
            expected=json.loads((HERE/'refined_exact_budget_results.json').read_text(encoding='utf8'))
            for key in ('alpha','budget_den','budgets_num','strict_scaled_margins','budget_surplus','binary_lower_mass','moment_215_lower_num','moment_437_lower_num'):
                req(result[key]==expected[key],'reference arithmetic mismatch: '+key)
        result.update(scope='computational candidate; all geometry and exact arithmetic rerun, all-N prose transfer separate',exact_intervals_sha256=rawsha,histogram_sha256=sha(hist),base_geometry=gbase,doubled_geometry=gd,negative_controls=2,reference=args.reference)
        print(json.dumps(result,indent=2))
        if args.output: args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--base',type=Path,required=True);ap.add_argument('--intervals',type=Path,required=True);ap.add_argument('--compiler',default='g++');ap.add_argument('--reference',action='store_true');ap.add_argument('--output',type=Path);run(ap.parse_args())
if __name__=='__main__': main()
