/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted from Formal Conjectures. The predicate and target header are unchanged.
-- The proof below derives a simultaneous interval of subsequential limits.
import ErdosProblems.Erdos486

open Filter Finset Real
open scoped Topology

def Set.HasLogDensity (A : Set ℕ) (d : ℝ) : Prop :=
  open scoped Classical in
  Tendsto (fun n : ℕ => (∑ k ≤ n with k ∈ A, (k : ℝ)⁻¹ / .log n : ℝ)) atTop (𝓝 d)

namespace Review486

open Erdos486
open scoped Classical

noncomputable section

/-- At each positive cutoff the inclusive and strict sums differ by one term. -/
def term (B : Set ℕ) (n : ℕ) : ℝ := if n ∈ B then (n : ℝ)⁻¹ else 0

def avg (B : Set ℕ) (n : ℕ) : ℝ :=
  (∑ m ∈ range (n + 1), term B m) / log n

theorem catalogue (B : Set ℕ) (d : ℝ) :
    B.HasLogDensity d ↔ Tendsto (avg B) atTop (𝓝 d) := by
  have E : (fun n : ℕ => (∑ k ≤ n with k ∈ B, (k : ℝ)⁻¹ / .log n : ℝ)) = avg B := by
    funext n
    rw [avg, Nat.range_succ_eq_Iic, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases h : k ∈ B <;> simp [term, h]
  rw [Set.HasLogDensity, E]

theorem strictSum (B : Set ℕ) (n : ℕ) :
    logSum B (n : ℝ) = ∑ m ∈ range n, term B m := by
  rw [logSum, Nat.ceil_natCast]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have h : (m : ℝ) < n := Nat.cast_lt.mpr (mem_range.mp hm)
  simp only [term, h, and_true]

theorem termNonneg (B : Set ℕ) (m : ℕ) : 0 ≤ term B m := by
  unfold term
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Compare both conventions at the same integer. -/
theorem sandwich (B : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    logAverage B n ≤ avg B n ∧ avg B n ≤ logAverage B n + 1 / log n := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hl := (Real.log_pos h).le
  have hu : term B n ≤ 1 := by
    unfold term
    split
    · exact inv_le_one_of_one_le₀ h.le
    · exact zero_le_one
  rw [avg, Finset.sum_range_succ, add_div, logAverage, strictSum]
  exact ⟨le_add_of_nonneg_right (div_nonneg (termNonneg B n) hl),
    add_le_add_right (div_le_div_of_nonneg_right hu hl) _⟩

/-- The strict average at n+1 uses the inclusive numerator at n and a
larger denominator. This one-sided comparison suffices for upcrossings. -/
theorem nextStrict (B : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    logAverage B ((n + 1 : ℕ) : ℝ) ≤ avg B n := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  rw [logAverage, strictSum, avg]
  exact div_le_div_of_nonneg_left (sum_nonneg fun m _ => termNonneg B m)
    (log_pos h) (log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr (Nat.le_succ n)))

/-- Both bounds occur cofinally at integer arguments of the strict average. -/
def Visits (B : Set ℕ) (a b : ℝ) : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, logAverage B n ≤ a) ∧
  (∀ N : ℕ, ∃ n ≥ N, b ≤ logAverage B n)

/-- At the first inclusive upcrossing, the strict and inclusive averages
straddle the requested value, including the two endpoints. -/
theorem crossing {B : Set ℕ} {a b d : ℝ} (visits : Visits B a b)
    (hd : d ∈ Set.Icc a b) (N : ℕ) :
    ∃ k ≥ N, 2 ≤ k ∧ logAverage B k ≤ d ∧ d ≤ avg B k := by
  obtain ⟨i, hi, hlow⟩ := visits.1 (max 2 N)
  have hi2 : 2 ≤ i := (le_max_left _ _).trans hi
  have hiN : N ≤ i := (le_max_right _ _).trans hi
  obtain ⟨j, hj, hhigh⟩ := visits.2 i
  have hex : ∃ k : ℕ, i ≤ k ∧ d ≤ avg B k :=
    ⟨j, hj, hd.2.trans (hhigh.trans (sandwich B (hi2.trans hj)).1)⟩
  let k := Nat.find hex
  have hk : i ≤ k ∧ d ≤ avg B k := Nat.find_spec hex
  refine ⟨k, hiN.trans hk.1, hi2.trans hk.1, ?_, hk.2⟩
  by_cases e : k = i
  · rw [e]
    exact hlow.trans hd.1
  have hi' : i ≤ k - 1 := by omega
  have prior : avg B (k - 1) < d :=
    lt_of_not_ge fun h => Nat.find_min hex (show k - 1 < k by omega) ⟨hi', h⟩
  have hnext := nextStrict B (hi2.trans hi')
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hnext
  exact hnext.trans prior.le

/-- A common sequence of integer cutoffs works for both normalizations. -/
theorem simultaneous {B : Set ℕ} {a b d : ℝ} (visits : Visits B a b)
    (hd : d ∈ Set.Icc a b) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (avg B ∘ u) atTop (𝓝 d) ∧
      Tendsto (fun j => logAverage B (u j)) atTop (𝓝 d) := by
  let pair := fun n : ℕ => (avg B n, logAverage B n)
  have hcluster : MapClusterPt (d, d) atTop pair := by
    refine mapClusterPt_iff_frequently.mpr ?_
    intro s hs
    obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp hs
    have decay : Tendsto (fun n : ℕ => 1 / log n) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
    obtain ⟨M, hM⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds hε))
    refine frequently_atTop.mpr ?_
    intro N
    obtain ⟨k, hk, hk2, l, r⟩ := crossing visits hd (max M N)
    have tiny : 1 / log k < ε := hM k ((le_max_left _ _).trans hk)
    have close := (sandwich B hk2).2
    refine ⟨k, (le_max_right _ _).trans hk, ball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist (avg B k) d) (dist (logAverage B k) d) < ε
    rw [Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  obtain ⟨u, strict, both⟩ := hcluster.tendsto_subseq
  rw [nhds_prod_eq] at both
  exact ⟨u, strict, both.fst, both.snd⟩

/-- These are Wang's actual recovery and deletion powers of two. -/
theorem cofinal :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧ ∃ X : (n : A) → Set (ZMod (n : ℕ)),
      Visits (survivors A X) (177 / 200) (49 / 50) := by
  let I := erdos486BlockInterface
  refine ⟨globalModuli I, globalModuli_infinite I, zero_not_mem_globalModuli I,
    globalResidues I, ?_, ?_⟩
  · intro N
    obtain ⟨t, h⟩ :=
      ((deletionCutoff_tendsto I).eventually (eventually_ge_atTop (N : ℝ))).exists
    exact ⟨dyadicNat (deletionExponent I t), Nat.cast_le (α := ℝ) |>.mp h, deletionCutoff_low I t⟩
  · intro N
    obtain ⟨t, h⟩ :=
      ((recoveryCutoff_tendsto I).eventually (eventually_ge_atTop (N : ℝ))).exists
    exact ⟨dyadicNat (recoveryExponent I t), Nat.cast_le (α := ℝ) |>.mp h, recoveryCutoff_high I t⟩

/-- Extension by the empty residue set implements the catalogue convention. -/
def pad (A : Set ℕ) (X : (n : A) → Set (ZMod (n : ℕ))) (n : ℕ) : Set (ZMod n) :=
  if h : n ∈ A then X ⟨n, h⟩ else ∅

def avoid (Y : (n : ℕ) → Set (ZMod n)) : Set ℕ :=
  {m : ℕ | ∀ n, 0 < n → n < m → (m : ZMod n) ∉ Y n}

theorem paddedSet {A : Set ℕ} (hA : 0 ∉ A) (X : (n : A) → Set (ZMod (n : ℕ))) :
    avoid (pad A X) = insert 0 (survivors A X) := by
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [avoid]
  rw [Set.mem_insert_iff, or_iff_right hm.ne']
  constructor
  · intro h
    refine ⟨hm, ?_⟩
    intro n hn
    have p : 0 < n.val := Nat.pos_of_ne_zero fun eq => hA (eq ▸ n.property)
    simpa only [pad, dif_pos n.property] using h n p hn
  · intro h n _ hn
    by_cases e : n ∈ A
    · rw [pad, dif_pos e]
      exact h.2 ⟨n, e⟩ hn
    · simp [pad, e]

theorem zeroInvisible (B : Set ℕ) : avg (insert 0 B) = avg B := by
  funext n
  unfold avg
  congr 1
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases h : m = 0 <;> simp [term, h]

/-- Every point of the closed interval occurs as a simultaneous limit for a
single fixed infinite system. Neither sequence has a limit. -/
theorem web :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧ ∃ X : (n : A) → Set (ZMod (n : ℕ)),
      (∀ d ∈ Set.Icc (177 / 200 : ℝ) (49 / 50),
        ∃ u : ℕ → ℕ, StrictMono u ∧
          Tendsto (avg (avoid (pad A X)) ∘ u) atTop (𝓝 d) ∧
          Tendsto (fun j => logAverage (survivors A X) (u j)) atTop (𝓝 d)) ∧
      (¬ ∃ d : ℝ, Tendsto (logAverage (survivors A X)) atTop (𝓝 d)) ∧
      (¬ ∃ d : ℝ, (avoid (pad A X)).HasLogDensity d) := by
  obtain ⟨A, inf, nozero, X, visits⟩ := cofinal
  refine ⟨A, inf, nozero, X, ?_⟩
  rw [paddedSet nozero X, zeroInvisible]
  refine ⟨fun _ h => simultaneous visits h, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    have unique (c : ℝ) (hc : c ∈ Set.Icc (177 / 200 : ℝ) (49 / 50)) : d = c := by
      obtain ⟨u, hu, _, h⟩ := simultaneous visits hc
      exact tendsto_nhds_unique
        (hd.comp (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)) h
    exact (by norm_num : (177 / 200 : ℝ) ≠ 49 / 50)
      ((unique _ (Set.left_mem_Icc.mpr (by norm_num))).symm.trans
        (unique _ (Set.right_mem_Icc.mpr (by norm_num))))
  · rintro ⟨d, hd⟩
    have lim := (catalogue _ _).mp hd
    rw [zeroInvisible] at lim
    have unique (c : ℝ) (hc : c ∈ Set.Icc (177 / 200 : ℝ) (49 / 50)) : d = c := by
      obtain ⟨u, hu, h, _⟩ := simultaneous visits hc
      exact tendsto_nhds_unique (lim.comp hu.tendsto_atTop) h
    exact (by norm_num : (177 / 200 : ℝ) ≠ 49 / 50)
      ((unique _ (Set.left_mem_Icc.mpr (by norm_num))).symm.trans
        (unique _ (Set.right_mem_Icc.mpr (by norm_num))))

theorem erdos_486 :
    ¬ ∀ X : (n : ℕ) → Set (ZMod n),
      ∃ d, {m : ℕ | ∀ n, 0 < n → n < m → (m : ZMod n) ∉ X n}.HasLogDensity d := by
  intro h
  obtain ⟨A, _, _, X, _, _, none⟩ := web
  exact none (h (pad A X))

end
end Review486
