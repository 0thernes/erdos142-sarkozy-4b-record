# Regenerating the doubled (19,23) exact witness

Retrieve the source and base schedule directly from the publicly referenced Tiruviluamala repository. The generator is at commit
059163751e408b5b9ebebb0ce750ddda023480d0 in C_4b_v2. Check SHA-256
43340dc95cdcc7bc9b7bde9ff4d2ca9f8c125c8851e96803df044474b2ec8268
for certify_q437_doubled.cpp and
96c0fba19c2a8ddbb7ec1f927d2849bd400092acef815f4783aa675fe08817a0
for q437_base_opt.txt.

Before the source line "// Emit exact 12-bit relative dyadic concavity-chord histogram!",
insert only the following output block. It leaves floating guidance, integer candidate
construction and exact checks untouched. The exported binary is in the local machine's
little-endian uint64 representation; the independent reader assumes little-endian.

~~~cpp
if (argc > 3) {
    std::ofstream audit(argv[3], std::ios::binary);
    uint64_t nrec = N, lrec = (uint64_t)span_f;
    if (span_f != (i128)lrec || !audit) return 3;
    audit.write((const char*)&nrec, sizeof(nrec));
    audit.write((const char*)&lrec, sizeof(lrec));
    for (int64_t i = 0; i < N; ++i) {
        uint64_t a = (uint64_t)istart[i], w = (uint64_t)Wint[i];
        if ((i128)a != istart[i] || (i128)w != Wint[i]) return 4;
        audit.write((const char*)&a, sizeof(a));
        audit.write((const char*)&w, sizeof(w));
    }
    if (!audit) return 5;
}
~~~

Compile with g++ -O3 -static -std=c++20 on the tested Windows UCRT GCC,
run with base schedule, generated histogram and exported interval paths.
Expect 13,286,025 records (212,576,416 bytes with 16-byte header).
The exact verified reference run has raw SHA-256
7b85c5aceef474571cbe40732413b54f5941e5576f238a793c583dba657e1d3e.
The generated histogram SHA-256 is
0530662a5b91abce284569e6288a722ed460bba16fcfce9247cb59e5c5440f09.

Floating guidance is not guaranteed bitwise reproducible across platforms.
A different regenerated output is a new candidate: rerun doubled437_verify.cpp
on all exact intervals, independently derive its histogram, then compute
all nine exact budget tests using that histogram. Never accept the output
solely because its reported floating objective matches. The strict reference
certificate is tied to its checked raw interval and histogram hashes.
