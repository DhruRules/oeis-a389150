module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The complete classification of OEIS A389150

The final theorem `A389150.classification` states the original proper-divisor
condition for all positive nonprimes. `A389150.twin_prime_intersection` gives
the four common terms with OEIS A014574.

The argument removes the largest prime factor (`peel`), restricts the possible
primes by which a parent can be extended (`prime_neighbor`), and verifies the
finite tree and its members (`listed_child` and `listed_good`).
-/

@[expose] public section

namespace A389150

/-- The proper-divisor condition from OEIS A389150. -/
def Good (n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → d < n → 1 < Nat.gcd (d ^ 2 - 1) n

private abbrev UnitSquare (p x : ℕ) := x ^ 2 ≡ 1 [MOD p]

private lemma of_dvd_sub {p x : ℕ} (hx : 0 < x) (h : p ∣ x ^ 2 - 1) :
    UnitSquare p x :=
  ((Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos hx 2))).2 h).symm

private lemma dvd_sub_of {p x : ℕ} (h : UnitSquare p x) : p ∣ x ^ 2 - 1 :=
  h.symm.dvd'

private lemma no_dvd {p x : ℕ} (hp : p.Prime) (h : UnitSquare p x) : ¬ p ∣ x := by
  intro hpx
  have hz : x ^ 2 ≡ 0 [MOD p] :=
    (Nat.modEq_zero_iff_dvd).2 (hpx.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.1 (h.symm.trans hz))

private lemma remove_factor {p x y : ℕ}
    (hx : UnitSquare p x) (hxy : UnitSquare p (x * y)) : UnitSquare p y := by
  rw [UnitSquare, mul_pow] at hxy
  simpa using (hx.mul_right (y ^ 2)).symm.trans hxy

private lemma witness {n d : ℕ} (h : Good n) (hd : 0 < d) (hdn : d ∣ n) (hlt : d < n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ UnitSquare r d := by
  obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd (ne_of_gt (h d hdn hlt))
  exact ⟨r, hr, hrn.trans (Nat.gcd_dvd_right _ _),
    of_dvd_sub hd (hrn.trans (Nat.gcd_dvd_left _ _))⟩

private lemma singleton {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (h : Good (a * p)) :
    UnitSquare p a := by
  have hlt : a < a * p := by nlinarith [hp.two_le]
  obtain ⟨r, hr, hrap, hrs⟩ := witness h ha (dvd_mul_right a p) hlt
  rcases hr.dvd_mul.1 hrap with hra | hrp
  · exact False.elim (no_dvd hr hrs hra)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).1 hrp
    exact hrs

/-- A repeated prime would divide its own complementary divisor. -/
theorem good_squarefree {n : ℕ} (hn : 0 < n) (h : Good n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.2 ?_
  intro p hp hd
  obtain ⟨k, hk⟩ := hd
  have hform : n = (p*k)*p := by rw [hk]; ring
  rw [hform] at h hn
  exact no_dvd hp (singleton (Nat.pos_of_mul_pos_right hn) hp h) (dvd_mul_right p k)

private lemma smaller_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : UnitSquare q p) : UnitSquare p q := by
  have hh := dvd_sub_of h
  have hp1 : 1 ≤ p := hp.one_le
  have hf : p ^ 2 - 1 = (p-1)*(p+1) := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hp1
    rw [hv]
    simp
    ring_nf
    omega
  rw [hf] at hh
  rcases hq.dvd_mul.1 hh with hl | hr
  · have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hl
    omega
  · have := Nat.le_of_dvd (by omega : 0 < p+1) hr
    have heq : q = p+1 := by omega
    rw [heq]
    have h1 : p+1 ≡ 1 [MOD p] := by simp [Nat.ModEq]
    simpa using h1.pow 2

private lemma pair {a p q : ℕ} (ha : 0 < a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : Good ((a*p)*q)) : UnitSquare p q := by
  have hlt : a < (a*p)*q := by nlinarith [hp.two_le, hq.two_le, Nat.le_mul_of_pos_right a hp.pos]
  obtain ⟨r,hr,hrn,hrs⟩ := witness h ha ((dvd_mul_right a p).trans (dvd_mul_right _ q)) hlt
  rcases hr.dvd_mul.1 hrn with hrap | hrq
  · rcases hr.dvd_mul.1 hrap with hra | hrp
    · exact False.elim (no_dvd hr hrs hra)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).1 hrp
      apply remove_factor hrs
      apply singleton (Nat.mul_pos ha hq.pos) hr
      simpa [mul_right_comm] using h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).1 hrq
    exact smaller_root hp hr hpq (remove_factor hrs (singleton (Nat.mul_pos ha hp.pos) hr h))

/-- Removing the largest prime preserves the condition. The remaining factor
and the removed prime also satisfy both directions of the square congruence. -/
theorem peel {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q) (h : Good (m*q)) :
    Good m ∧ q ∣ m^2-1 ∧ (∀ r : ℕ, r.Prime → r ∣ m → r < q ∧ r ∣ q^2-1) := by
  have hmq := singleton hm hq h
  have hrel (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) : r < q ∧ UnitSquare r q := by
    have hne : r ≠ q := by rintro rfl; exact no_dvd hr hmq hrm
    have hlt := lt_of_le_of_ne (hmax r hr hrm) hne
    obtain ⟨a, he⟩ := hrm
    rw [he, mul_comm r a] at h
    exact ⟨hlt, pair (Nat.pos_of_mul_pos_left (he ▸ hm)) hr hq hlt h⟩
  refine ⟨?_, dvd_sub_of hmq, fun r hr hrm => ⟨(hrel r hr hrm).1, dvd_sub_of (hrel r hr hrm).2⟩⟩
  intro d hdm hlt
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  obtain ⟨r, hr, hrn, hrs⟩ := witness h (Nat.mul_pos hd hq.pos)
    (Nat.mul_dvd_mul_right hdm q) ((Nat.mul_lt_mul_right hq.pos).2 hlt)
  have hrm : r ∣ m := by
    rcases hr.dvd_mul.1 hrn with hl | hrq
    · exact hl
    · exact False.elim (no_dvd hr hrs (hrq.trans (dvd_mul_left q d)))
  have hs : UnitSquare r d := remove_factor (hrel r hr hrm).2 (by simpa [mul_comm] using hrs)
  exact hr.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right _ hm) (Nat.dvd_gcd (dvd_sub_of hs) hrm))

end A389150

namespace A389150

/-- Peel the greatest prime factor of a composite positive integer. -/
theorem split_largest {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    ∃ m q : ℕ, 1 < m ∧ m < n ∧ q.Prime ∧ n = m * q ∧
      ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q := by
  let S := n.primeFactors
  have hS : S.Nonempty := Nat.nonempty_primeFactors.mpr hn
  let q := S.max' hS
  have hqS : q ∈ S := Finset.max'_mem S hS
  obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hqS
  obtain ⟨m, hmul⟩ := hd
  have he : n = m * q := by simpa [mul_comm] using hmul
  have hm : 1 < m := by
    by_contra! h
    interval_cases m <;> simp_all
  refine ⟨m, q, hm, ?_, hq, he, ?_⟩
  · rw [he]
    exact lt_mul_of_one_lt_right (by omega) hq.one_lt
  · intro r hr hrd
    apply Finset.le_max'
    apply Nat.mem_primeFactors.mpr
    exact ⟨hr, hrd.trans (he ▸ dvd_mul_right m q), by omega⟩

/-- The sole two-prime base of the descent is 2 times 3. -/
theorem prime_pair_base {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hd : q ∣ p ^ 2 - 1) : p = 2 ∧ q = 3 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have he : p = p - 1 + 1 := by omega
    have hs : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    nlinarith [congrArg (fun k : ℕ => k * (p + 1)) he, Nat.sub_add_cancel hs]
  rw [hfac] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
    omega
  · have := Nat.le_of_dvd (show 0 < p + 1 by omega) h
    rcases hp.eq_two_or_odd with hp' | hp' <;>
      rcases hq.eq_two_or_odd with hq' | hq' <;> omega

end A389150

namespace A389150

/-- In a squarefree parent, mutual square congruences leave only its two neighbors. -/
theorem prime_neighbor {m q : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hq : q.Prime) (hq2 : 2 < q) (hqm : q ∣ m ^ 2 - 1)
    (hmq : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ q ^ 2 - 1) :
    q = m - 1 ∨ q = m + 1 := by
  have hqpos : 1 < q ^ 2 := by nlinarith
  have hd : m ∣ q ^ 2 - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply (Nat.prod_primeFactors_dvd_iff (by omega)).2
    intro r hr
    obtain ⟨hp, hrm, _⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.mem_primeFactors.mpr ⟨hp, hmq _ hp hrm, by omega⟩
  have hsquare : (q : ZMod m) ^ 2 = 1 := by
    have he := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q ^ 2)).2 hd
    simpa using ((ZMod.natCast_eq_natCast_iff 1 (q ^ 2) m).2 he).symm
  rw [pow_two, mul_self_tsub_one] at hqm
  rcases hq.dvd_mul.mp hqm with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- q divides m + 1.
    by_cases ht1 : t = 1
    · exact Or.inr (by simpa [ht1] using ht.symm)
    have htpos : 0 < t := by
      by_contra! hh
      simp [show t = 0 by omega] at ht
    have ht2 : 2 ≤ t := by omega
    have htlt : t < m := by nlinarith
    have hqlt : q < m := by nlinarith
    have hz : (q : ZMod m) * (t : ZMod m) = 1 := by
      have hc := congrArg (fun x : ℕ => (x : ZMod m)) ht
      simpa using hc.symm
    have hzt : (t : ZMod m) = (q : ZMod m) := by
      linear_combination (q : ZMod m) * hz - (t : ZMod m) * hsquare
    have htq := ((ZMod.natCast_eq_natCast_iff t q m).1 hzt).eq_of_lt_of_lt htlt hqlt
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
    exfalso
    apply (Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two)
    refine ⟨k * (k + 1), ?_⟩
    rw [htq, hk] at ht
    nlinarith
  · -- q divides m - 1.
    by_cases ht1 : t = 1
    · exact Or.inl (by simpa [ht1] using ht.symm)
    have htpos : 0 < t := by
      by_contra! hh
      simp [show t = 0 by omega] at ht
      omega
    have ht2 : 2 ≤ t := by omega
    have hplus : m = q * t + 1 := by omega
    have hsumpos : 0 < q + t := by omega
    have hsumlt : q + t < m := by nlinarith [Nat.mul_le_mul (by omega : 1 ≤ q - 1) (by omega : 1 ≤ t - 1)]
    have hz : (q : ZMod m) * (t : ZMod m) + 1 = 0 := by
      have hc := congrArg (fun x : ℕ => (x : ZMod m)) hplus
      simpa using hc.symm
    have hzsum : ((q + t : ℕ) : ZMod m) = 0 := by
      push_cast
      linear_combination (q : ZMod m) * hz - (t : ZMod m) * hsquare
    exact False.elim <| (not_le_of_gt hsumlt) <|
      Nat.le_of_dvd hsumpos ((ZMod.natCast_eq_zero_iff _ _).1 hzsum)

end A389150

namespace A389150

/-- The ten composite integers in the classification. -/
def ListedComposite (n : ℕ) : Prop :=
  n ∈ [6, 30, 42, 870, 930, 1722, 1806, 863970, 2963562, 2967006]

/-- All prime-neighbor extensions stay in the displayed list. -/
theorem listed_child {m q : ℕ} (hm : ListedComposite m) (hq : q.Prime)
    (h : q + 1 = m ∨ q = m + 1) : ListedComposite (m * q) := by
  have hq' : q = m - 1 ∨ q = m + 1 := by omega
  rcases hq' with rfl | rfl <;>
    simp only [ListedComposite, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold ListedComposite <;> first | decide +kernel | norm_num at hq

/-- Products of all sublists, including the empty product. -/
private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => subproducts ps ++ (subproducts ps).map (p * ·)

private theorem mem_subproducts_of_dvd {ps : List ℕ} {d : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : d ∣ ps.prod) : d ∈ subproducts ps := by
  induction ps generalizing d with
  | nil => simpa [subproducts] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp (show d ∣ p * ps.prod from hd)
    have hbp : b ∈ subproducts ps := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) hb
    rcases (Nat.dvd_prime (hp p List.mem_cons_self)).mp ha with rfl | rfl
    · simp [subproducts, hbp]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hbp, rfl⟩)

private theorem good_of_subproducts (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p)
    (h : ∀ d ∈ subproducts ps, d < ps.prod → 1 < Nat.gcd (d ^ 2 - 1) ps.prod) :
    ∀ d : ℕ, d ∣ ps.prod → d < ps.prod → 1 < Nat.gcd (d ^ 2 - 1) ps.prod := by
  intro d hd
  exact h d (mem_subproducts_of_dvd hp hd)

/-- Direct verification of the defining property on each composite term. -/
theorem listed_good {n : ℕ} (h : ListedComposite n) :
    ∀ d : ℕ, d ∣ n → d < n → 1 < Nat.gcd (d ^ 2 - 1) n := by
  simp only [ListedComposite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | apply good_of_subproducts [2, 3]
    | apply good_of_subproducts [2, 3, 5]
    | apply good_of_subproducts [2, 3, 7]
    | apply good_of_subproducts [2, 3, 5, 29]
    | apply good_of_subproducts [2, 3, 5, 31]
    | apply good_of_subproducts [2, 3, 7, 41]
    | apply good_of_subproducts [2, 3, 7, 43]
    | apply good_of_subproducts [2, 3, 5, 31, 929]
    | apply good_of_subproducts [2, 3, 7, 41, 1721]
    | apply good_of_subproducts [2, 3, 7, 41, 1723]
  all_goals decide +kernel

/-- Each listed composite is a positive nonprime. -/
theorem listed_composite {n : ℕ} (h : ListedComposite n) : 1 < n ∧ ¬ n.Prime := by
  simp only [ListedComposite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- The subsidiary OEIS question asks which terms lie between twin primes. -/
theorem listed_twin_centers {n : ℕ} (h : ListedComposite n) :
    ((n - 1).Prime ∧ (n + 1).Prime) ↔ n ∈ [6, 30, 42, 1722] := by
  simp only [ListedComposite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

end A389150

namespace A389150

/-- Every composite number with the proper-divisor property occurs in the table. -/
theorem listed_of_good {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : Good n) :
    ListedComposite n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, q, hm, hlt, hq, he, hmax⟩ := split_largest hn hc
    rw [he] at h ⊢
    obtain ⟨hgood, hqm, hrel⟩ := peel (by omega) hq hmax h
    by_cases hp : m.Prime
    · obtain ⟨rfl, rfl⟩ := prime_pair_base hp hq (hrel m hp (dvd_refl m)).1 hqm
      unfold ListedComposite
      decide
    · have listed := ih m hlt hm hp hgood
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hsmall := (hrel r hr hrm).1
      have hq2 : 2 < q := lt_of_le_of_lt hr.two_le hsmall
      have hneighbor := prime_neighbor hm (good_squarefree (by omega) hgood) hq hq2 hqm
        (fun p hpr hdvd => (hrel p hpr hdvd).2)
      exact listed_child listed hq (by omega)

/-- The classification in exactly the positive, nonprime domain of OEIS A389150. -/
theorem classification (n : ℕ) :
    (0 < n ∧ ¬ n.Prime ∧
      ∀ d : ℕ, d ∣ n → d < n → 1 < Nat.gcd (d ^ 2 - 1) n) ↔
    n ∈ [1, 6, 30, 42, 870, 930, 1722, 1806, 863970, 2963562, 2967006] := by
  rw [List.mem_cons]
  change (0 < n ∧ ¬ n.Prime ∧ Good n) ↔ n = 1 ∨ ListedComposite n
  constructor
  · rintro ⟨hn, hc, h⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    · exact Or.inr (listed_of_good (by omega) hc h)
  · rintro (rfl | hl)
    · refine ⟨by decide, Nat.not_prime_one, ?_⟩
      intro d hd hdlt
      have := Nat.dvd_one.mp hd
      omega
    · obtain ⟨hn, hc⟩ := listed_composite hl
      exact ⟨by omega, hc, listed_good hl⟩

/-- The common terms with OEIS A014574, the midpoints of twin primes. -/
theorem twin_prime_intersection (n : ℕ) :
    ((0 < n ∧ ¬ n.Prime ∧ Good n) ∧ (n - 1).Prime ∧ (n + 1).Prime) ↔
    n ∈ [6, 30, 42, 1722] := by
  constructor
  · rintro ⟨h, hm, hp⟩
    have hl := (classification n).mp h
    rw [List.mem_cons] at hl
    rcases hl with rfl | hc
    · exact False.elim (Nat.not_prime_zero hm)
    · exact (listed_twin_centers hc).mp ⟨hm, hp⟩
  · intro hl
    have hc : ListedComposite n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> unfold ListedComposite <;> decide
    have ht := (listed_twin_centers hc).mpr hl
    exact ⟨(classification n).mpr (List.mem_cons_of_mem _ hc), ht⟩

end A389150

#print axioms A389150.classification
#print axioms A389150.twin_prime_intersection
