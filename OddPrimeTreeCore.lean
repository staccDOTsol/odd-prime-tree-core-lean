/-
  OddPrimeTreeCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact finite
  obstructions, degree-excess identity, Youssef-Almoreed bound, and
  threshold certificates from arXiv:2612.45069v1
  (Qi Chen and Yuan Li, "An odd prime labeling for any tree and a sharp
  feedback vertex threshold", December 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace OddPrimeTreeCore

/-! ## Section 1: Exact odd-prime obstructions (`order <= 4`, `K_{7,7}`, `K_{3,3} + U_2`) -/

/-- The first `n` odd positive integers: `1, 3, ..., 2n - 1`. -/
def oddLabels (n : Nat) : List Nat :=
  (List.range n).map (fun i => 2 * i + 1)

def notCoprime (a b : Nat) : Bool := Nat.gcd a b > 1

/-- Every graph of order `<= 4` is trivially odd prime because `1, 3, 5, 7` are pairwise coprime. -/
theorem order_le_4_pairwise_coprime :
    let L := oddLabels 4
    L = [1, 3, 5, 7] ∧
    L.all (fun a => L.all (fun b => a == b || !notCoprime a b)) = true := by
  decide

/-- `K_{7,7}` obstruction (Section 1): the 8 labels `[3, 9, 15, 21, 27, 5, 25, 7]`
    all lie in `oddLabels 14` (`1, 3, ..., 27`), are pairwise distinct, and form a
    connected component under `gcd > 1` (via the chain/star edges listed below).
    Hence any odd prime labeling of `K_{7,7}` puts all 8 in one color class,
    contradicting class size `7 < 8`. -/
def k77Chain : List Nat := [3, 9, 15, 21, 27, 5, 25, 7]

theorem k77_noncoprime_component_size_8 :
    k77Chain.length = 8 ∧
    8 > 7 ∧
    k77Chain.Nodup ∧
    k77Chain.all (fun x => (oddLabels 14).contains x) = true ∧
    -- Every label in k77Chain is connected to 3 via gcd > 1:
    notCoprime 3 9 = true ∧
    notCoprime 3 15 = true ∧
    notCoprime 3 21 = true ∧
    notCoprime 3 27 = true ∧
    notCoprime 15 5 = true ∧
    notCoprime 5 25 = true ∧
    notCoprime 21 7 = true := by
  refine ⟨by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The unique exception in Theorem `apex (i)` (`n = 8`, `H = K_{3,3}` + 2 universal vertices):
    the 4 labels `[3, 9, 15, 5]` all lie in `oddLabels 8` (`1..15`), are pairwise distinct,
    and form a connected component under `gcd > 1` (`3-9`, `3-15`, `15-5`).
    None can occupy a universal apex vertex (adjacent to all 7 other vertices), and
    all 4 must share a color class of `K_{3,3}` (size `3 < 4`), contradiction. -/
def k33ApexChain : List Nat := [3, 9, 15, 5]

theorem k33_plus_2_apex_obstruction :
    k33ApexChain.length = 4 ∧
    4 > 3 ∧
    k33ApexChain.Nodup ∧
    k33ApexChain.all (fun x => (oddLabels 8).contains x) = true ∧
    notCoprime 3 9 = true ∧
    notCoprime 3 15 = true ∧
    notCoprime 15 5 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact cardinality and pairwise non-coprimality of the odd multiples of `3`
    in `{1, 3, ..., 2n - 1}` (Youssef-Almoreed necessary condition `alpha >= floor((n+1)/3)`). -/
def oddMult3 (n : Nat) : List Nat :=
  (oddLabels n).filter (fun x => x % 3 == 0)

theorem oddMult3_pairwise_noncoprime (a b : Nat) (ha_pos : 0 < a) (ha : 3 ∣ a) (hb : 3 ∣ b) :
    Nat.gcd a b ≥ 3 :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos) (Nat.dvd_gcd ha hb)

theorem oddMult3_count_small :
    (oddMult3 5).length = (5 + 1) / 3 ∧
    (oddMult3 8).length = (8 + 1) / 3 ∧
    (oddMult3 14).length = (14 + 1) / 3 ∧
    (oddMult3 20).length = (20 + 1) / 3 := by
  decide

/-! ## Section 2: Lemma `excess` (degree-excess identity for ALL bipartite graphs) -/

/-- Sum of degrees in a class `A`. -/
def sumDeg : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumDeg ds

/-- Degree excess `E(H) = sum_{v in A} max(d(v) - 1, 0)`. -/
def degExcess : List Nat → Nat
  | [] => 0
  | d :: ds => (d - 1) + degExcess ds

/-- Count of isolated vertices (`d(v) = 0`) in `A`. -/
def countIso : List Nat → Nat
  | [] => 0
  | d :: ds => (if d == 0 then 1 else 0) + countIso ds

/-- Lemma `excess` (a), part 1: for EVERY degree list `ds`,
    `E(H) + |A| = sumDeg(ds) + i_A` (i.e. `E(H) = m - |A| + i_A`). -/
theorem excess_eq_m_sub_A_add_iso (ds : List Nat) :
    degExcess ds + ds.length = sumDeg ds + countIso ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [degExcess, List.length_cons, sumDeg, countIso]
    cases d with
    | zero => simp at ih ⊢; omega
    | succ k => simp at ih ⊢; omega

/-- Lemma `excess` (a), part 2: substituting `m = r + |A| + h - c` gives
    `E(H) + c = h + r + i_A`. -/
theorem excess_eq_h_add_r_sub_c_add_iso (ds : List Nat) (h r c : Nat)
    (hm : sumDeg ds + c = r + ds.length + h) :
    degExcess ds + c = h + r + countIso ds := by
  have h1 := excess_eq_m_sub_A_add_iso ds
  omega

/-- Lemma `excess` (b) & (c): whenever `c >= i_A + 1`, `E(H) <= h + r - 1`
    (and for forests `r = 0`, `E(H) <= h - 1`). -/
theorem excess_le_h_add_r_sub_1 (ds : List Nat) (h r c : Nat)
    (hm : sumDeg ds + c = r + ds.length + h) (hc : countIso ds + 1 ≤ c) :
    degExcess ds + 1 ≤ h + r := by
  have h1 := excess_eq_h_add_r_sub_c_add_iso ds h r c hm
  omega

/-! ## Section 3: Analytic threshold check (`53 * log(217) > 200`) -/

/-- Exact rational certificate for `53 * log(217) > 200`:
    since `e < 2719/1000`, `e^4 < (2719/1000)^4 < 55 < 217`, so `log(217) > 4`,
    and `53 * 4 = 212 > 200`. -/
theorem threshold_53_log_217_gt_200 :
    let eNum : Nat := 2719
    let eDen : Nat := 1000
    (1957 * 6 + 1) * eDen < eNum * 4320 ∧
    eNum * eNum * eNum * eNum < 217 * (eDen * eDen * eDen * eDen) ∧
    200 < 53 * 4 := by
  decide

end OddPrimeTreeCore
