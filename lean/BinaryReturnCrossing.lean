/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue.
Weighted length-bucket extraction for binary return codes.
The exponential-over-polynomial lemma is adapted from the author's Wave 8
SarkozyIntervalMomentCRT.lean (commit 416486b01fa50e87ffe1b598c9950ddb176c395f).
Naslund and Chen are credited for the interval-moment criterion and return-code method.
-/
import Lean

set_option autoImplicit false
set_option warningAsError true

namespace ReturnCode

theorem exp_beats_poly_nat (u v C d : Nat) (hu : 0 < u) (huv : u < v) :
    ∃ K : Nat, C * (K + 1) ^ d * u ^ K ≤ v ^ K := by
  have hbernoulli : ∀ k : Nat, u ^ k + k * u ^ (k - 1) ≤ (u + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (u + 1) ^ (k + 2) = (u + 1) ^ (k + 1) * (u + 1) := Nat.pow_succ _ _
        rw [h1]
        have h2 := Nat.mul_le_mul_right (u + 1) ih
        have hpow_k1 : u ^ (k + 1) = u ^ k * u := Nat.pow_succ u k
        have hpow_k2 : u ^ (k + 2) = u ^ (k + 1) * u := Nat.pow_succ u (k + 1)
        have hstep : u ^ (k + 2) + (k + 2) * u ^ (k + 1) ≤
            (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) := by
          have heq : (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) =
              u ^ (k + 2) + (k + 2) * u ^ (k + 1) + (k + 1) * u ^ k := by
            rw [hpow_k2, hpow_k1]; grind
          omega
        exact Nat.le_trans hstep h2
  have hdouble : 2 * u ^ u ≤ v ^ u := by
    have hb := hbernoulli u
    have heq : u * u ^ (u - 1) = u ^ u := by
      cases u with
      | zero => omega
      | succ u' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [heq] at hb
    have h2 : 2 * u ^ u ≤ (u + 1) ^ u := by omega
    exact Nat.le_trans h2 (Nat.pow_le_pow_left huv u)
  have hpow2_poly : ∀ (e : Nat) (B : Nat), ∃ M : Nat, B * (M + 1) ^ e ≤ 2 ^ M := by
    intro e
    induction e with
    | zero =>
      intro B
      have hlin : ∀ n : Nat, n < 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Nat.pow_succ]; omega
      exact ⟨B, by simp; exact Nat.le_of_lt (hlin B)⟩
    | succ e ih =>
      intro B
      have hlin_le : ∀ n : Nat, n + 1 ≤ 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Nat.pow_succ]; omega
      obtain ⟨m, hm⟩ := ih (B * 2 ^ (e + 1))
      refine ⟨2 * m, ?_⟩
      have h1 : 2 * m + 1 ≤ 2 * (m + 1) := by omega
      have h2 : (2 * m + 1) ^ (e + 1) ≤ 2 ^ (e + 1) * ((m + 1) ^ e * (m + 1)) := by
        calc (2 * m + 1) ^ (e + 1) ≤ (2 * (m + 1)) ^ (e + 1) := Nat.pow_le_pow_left h1 (e + 1)
          _ = 2 ^ (e + 1) * (m + 1) ^ (e + 1) := Nat.mul_pow 2 (m + 1) (e + 1)
          _ = 2 ^ (e + 1) * ((m + 1) ^ e * (m + 1)) := by rw [Nat.pow_succ (m + 1) e]
      calc B * (2 * m + 1) ^ (e + 1)
          ≤ B * (2 ^ (e + 1) * ((m + 1) ^ e * (m + 1))) := Nat.mul_le_mul_left B h2
        _ = (B * 2 ^ (e + 1) * (m + 1) ^ e) * (m + 1) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
        _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm (hlin_le m)
        _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
  obtain ⟨M, hM⟩ := hpow2_poly d (C * u ^ d)
  refine ⟨u * M, ?_⟩
  have hle1 : u * M + 1 ≤ u * (M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hle2 : C * (u * M + 1) ^ d ≤ 2 ^ M := by
    calc C * (u * M + 1) ^ d ≤ C * (u * (M + 1)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle1 d)
      _ = C * (u ^ d * (M + 1) ^ d) := by rw [Nat.mul_pow]
      _ = C * u ^ d * (M + 1) ^ d := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ M := hM
  calc C * (u * M + 1) ^ d * u ^ (u * M)
      ≤ 2 ^ M * u ^ (u * M) := Nat.mul_le_mul_right _ hle2
    _ = (2 * u ^ u) ^ M := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (v ^ u) ^ M := Nat.pow_le_pow_left hdouble M
    _ = v ^ (u * M) := (Nat.pow_mul v u M).symm


abbrev Term := Nat × Nat

def mass (xs : List Term) : Nat := (xs.map Prod.snd).sum

def bin (xs : List Term) (k : Nat) : Nat := mass (xs.filter fun x => x.1 == k)

def words (alphabet : List Term) : Nat → List Term
  | 0 => [(0, 1)]
  | n+1 => alphabet.flatMap fun x => (words alphabet n).map fun y => (x.1+y.1,x.2*y.2)

theorem sum_map_mul (a : Nat) (xs : List Term) :
    mass (xs.map fun y => (a + y.1, a * y.2)) = a * mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [List.map_cons, mass, List.sum_cons] at *
    rw [Nat.mul_add, ← ih]

theorem mass_shift (x : Term) (xs : List Term) :
    mass (xs.map fun y => (x.1 + y.1, x.2 * y.2)) = x.2 * mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    simp only [List.map_cons, mass, List.sum_cons] at *
    rw [Nat.mul_add, ← ih]

theorem mass_flat (a xs : List Term) :
    mass (a.flatMap fun x => xs.map fun y => (x.1+y.1,x.2*y.2)) = mass a * mass xs := by
  induction a with
  | nil => simp [mass]
  | cons x a ih =>
    rw [List.flatMap_cons]
    have h : mass ((xs.map fun y => (x.1+y.1,x.2*y.2)) ++
      a.flatMap (fun x => xs.map fun y => (x.1+y.1,x.2*y.2))) =
      mass (xs.map fun y => (x.1+y.1,x.2*y.2)) +
      mass (a.flatMap fun x => xs.map fun y => (x.1+y.1,x.2*y.2)) := by
      simp [mass, List.sum_append]
    rw [h, mass_shift, ih]
    simp [mass, Nat.add_mul]

theorem mass_words (a : List Term) (n : Nat) :
    mass (words a n) = (mass a)^n := by
  induction n with
  | zero => simp [words, mass]
  | succ n ih => rw [words, mass_flat, ih, Nat.pow_succ, Nat.mul_comm]

theorem words_bounded (a : List Term) (L n : Nat)
    (ha : ∀ x ∈ a, x.1 ≤ L) : ∀ x ∈ words a n, x.1 ≤ n*L := by
  induction n with
  | zero =>
      intro x hx
      simp [words] at hx
      subst x
      simp
  | succ n ih =>
      intro x hx
      rw [words, List.mem_flatMap] at hx
      obtain ⟨u, hu, hv⟩ := hx
      rw [List.mem_map] at hv
      obtain ⟨v, hv, rfl⟩ := hv
      have h1 := ha u hu
      have h2 := ih v hv
      rw [Nat.succ_mul]
      omega

def bins (xs : List Term) (L : Nat) : List Nat :=
    (List.range (L+1)).map (bin xs)

theorem sum_zip (a b : Nat → Nat) (ks : List Nat) :
    (ks.map (fun k => a k+b k)).sum = (ks.map a).sum+(ks.map b).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem bin_cons (x : Term) (xs : List Term) (k : Nat) :
    bin (x::xs) k = (if x.1 = k then x.2 else 0) + bin xs k := by
  by_cases h : x.1 = k <;> simp [bin,mass,h]

theorem unit_sum (m a v : Nat) (h : a<m) :
    ((List.range m).map (fun k => if a = k then v else 0)).sum = v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    by_cases he : a=m
    · subst a
      have hz : ∀ l : List Nat, (∀ k ∈ l, k < m) →
          (l.map (fun k => if m = k then v else 0)).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons k ks ih =>
          have hk := hl k (by simp)
          have hrest : ∀ x ∈ ks, x < m := by
            intro x hx; apply hl; simp [hx]
          have hne : m ≠ k := by omega
          simp [hne, ih hrest]
      have hr := hz (List.range m) (fun k hk => List.mem_range.mp hk)
      simp [hr]
    · have hr := ih (by omega)
      have hne : a ≠ m := he
      simp [hr,hne]

theorem bins_sum (xs : List Term) (L : Nat) (h : ∀ x ∈ xs, x.1 ≤ L) :
    (bins xs L).sum = mass xs := by
  induction xs with
  | nil =>
    have hz : ∀ l : List Nat, (l.map (bin [])).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons k ks ih => simp [bin,mass] at *; exact ih
    exact hz _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest : ∀ y ∈ xs, y.1 ≤ L := by intro y hy; apply h; simp [hy]
    simp only [bins] at *
    have he : (List.range (L+1)).map (bin (x::xs)) =
      (List.range (L+1)).map (fun k => (if x.1 = k then x.2 else 0)+bin xs k) := by
        apply List.map_congr_left
        intro k hk
        exact bin_cons x xs k
    rw [he,sum_zip,unit_sum (L+1) x.1 x.2 (by omega),ih hrest]
    rfl

theorem list_sum_bound (xs : List Nat) (B : Nat) (h : ∀ v ∈ xs, v ≤ B) :
    xs.sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest : ∀ y ∈ xs, y ≤ B := by intro y hy; apply h; simp [hy]
    have h2 := ih hrest
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- If a finite weighted variable-length code has normalized total mass > D,
    some finite concatenation depth has mass strictly greater than D^n in one
    exact length bucket. Terms denote (length, lower weight numerator). -/
theorem fixed_length_crossing (a : List Term) (D L : Nat)
    (hD : 0 < D) (hm : D < mass a)
    (hL : ∀ x ∈ a, x.1 ≤ L) :
    ∃ n k : Nat, k ≤ n*L ∧ D^n < bin (words a n) k := by
  obtain ⟨n, hn⟩ := exp_beats_poly_nat D (mass a) (2*(L+1)) 1 hD hm
  rw [Nat.pow_one] at hn
  have hlen : n*L+1 < 2*(L+1)*(n+1) := by
    rw [Nat.mul_comm n L,Nat.mul_assoc,Nat.mul_succ,Nat.add_mul,Nat.one_mul]
    omega
  have hstrict : (n*L+1)*D^n < 2*(L+1)*(n+1)*D^n := Nat.mul_lt_mul_of_pos_right hlen (Nat.pow_pos hD)
  have hb : (n*L+1)*D^n < (mass a)^n := Nat.lt_of_lt_of_le hstrict hn
  by_cases hex : ∃ k : Nat, k ≤ n*L ∧ D^n < bin (words a n) k
  · obtain ⟨k,hk,hv⟩ := hex; exact ⟨n,k,hk,hv⟩
  · exfalso
    have hbs : (bins (words a n) (n*L)).sum = (mass a)^n := by
      rw [bins_sum _ _ (words_bounded a L n hL),mass_words]
    have hbound : ∀ v ∈ bins (words a n) (n*L), v ≤ D^n := by
      intro v hv
      simp only [bins,List.mem_map] at hv
      obtain ⟨k,hk,rfl⟩ := hv
      have hk2 : k ≤ n*L := by have := List.mem_range.mp hk; omega
      exact Nat.le_of_not_gt (fun hgt => hex ⟨k,hk2,hgt⟩)
    have hs := list_sum_bound _ _ hbound
    simp [bins] at hs hbs
    omega

def binaryD28Mass : List Term :=
  [(2, 136094970505597367660335198281352931032),
  (3, 83068368501780803341566920081494786016),
  (4, 75377054421023521532647587117415287656),
  (5, 32498543727325801999090602758537745530),
  (6, 9438964472138877277213464427760385864),
  (7, 2718609154108653128493344323573342816),
  (8, 772721738750907946443216138646747060),
  (9, 222825066645435040851148156353532598),
  (10, 64268569243814180382171262343233876),
  (11, 18531904271689921074545909297227356),
  (12, 5343671149546020541041775164356144),
  (13, 1540854021663678350024679907815286),
  (14, 444307149938623941225936237077222),
  (15, 128116502343298161865103822467148),
  (16, 36942549059930756213906455972134),
  (17, 10652430236554400894478631964934),
  (18, 3071642755919566194585733198250),
  (19, 885713747211279769381180747980),
  (20, 255398295576551926118136001934),
  (21, 73646183088421935104940001968),
  (22, 21237625314814477360184597378),
  (23, 6125522905782672925556721008),
  (24, 1767638233227726624010726916),
  (25, 510969481970457236903111536),
  (26, 148205440958660227898334086),
  (27, 43101044189556056113886060),
  (28, 12653842166675871559578308),
  (29, 3799535355291732219496264)]

theorem binaryD28_mass_certificate :
    mass binaryD28Mass = 340282366920940157728534807561431274360 ∧
    340282366920938463463374607431768211456 < mass binaryD28Mass ∧
    ∀ x ∈ binaryD28Mass, x.1 ≤ 29 := by
  refine ⟨by decide, by decide, ?_⟩
  intro x hx
  simp [binaryD28Mass] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide

theorem binaryD28_fixed_length_crossing :
    ∃ n k : Nat, k ≤ n*29 ∧ 340282366920938463463374607431768211456^n < bin (words binaryD28Mass n) k :=
  fixed_length_crossing binaryD28Mass 340282366920938463463374607431768211456 29 (by decide)
    binaryD28_mass_certificate.2.1 binaryD28_mass_certificate.2.2


end ReturnCode
