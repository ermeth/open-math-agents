import OMAReductions.R_oeis_a053599_R1
import Mathlib.Algebra.BigOperators.Intervals

namespace A053599Bij

open Finset OMA.S_oeis_a053599

/-- Raised sets with minimum `m` and maximum `L`. -/
def Rf (m L : ℕ) : Finset (Finset ℕ) :=
  (Ioo (max m (L - m)) L).powerset.image (fun T => insert m (insert L T))

/-- Palindromic sets with minimum `u` and maximum `v`, determined by their lower half. -/
def Pf (u v : ℕ) : Finset (Finset ℕ) :=
  ((Ioc u ((u + v) / 2)).filter (· < v)).powerset.image
    (fun T => insert u (insert v (T ∪ T.image (fun x => u + v - x))))


theorem mem_Rf {m L : ℕ} {X : Finset ℕ} (hX : X ∈ Rf m L) (hmL : m < L) (hm1 : 1 ≤ m) :
    m ∈ X ∧ L ∈ X ∧ ∀ x ∈ X, m ≤ x ∧ x ≤ L ∧ (m ≠ x → L < m + x) := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hX
  have hT' := mem_powerset.mp hT
  refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
  intro x hx
  rcases mem_insert.mp hx with h | hx
  · subst h
    exact ⟨le_refl _, hmL.le, fun h => absurd rfl h⟩
  rcases mem_insert.mp hx with h | hx
  · subst h
    exact ⟨hmL.le, le_refl _, fun _ => by omega⟩
  have := mem_Ioo.mp (hT' hx)
  refine ⟨by omega, by omega, fun _ => ?_⟩
  have := le_max_right m (L - m)
  omega

theorem mem_Pf {u v : ℕ} {X : Finset ℕ} (hX : X ∈ Pf u v) (huv : u ≤ v) :
    u ∈ X ∧ v ∈ X ∧ ∀ x ∈ X, u ≤ x ∧ x ≤ v ∧ u + v - x ∈ X := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hX
  have hT' := mem_powerset.mp hT
  have hb : ∀ x ∈ T, u < x ∧ x ≤ (u + v) / 2 ∧ x < v := by
    intro x hx
    have := mem_filter.mp (hT' hx)
    have := mem_Ioc.mp this.1
    omega
  refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨le_refl _, huv, ?_⟩
    rw [show x + v - x = v by omega]
    exact mem_insert_of_mem (mem_insert_self _ _)
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨huv, le_refl _, ?_⟩
    rw [show u + x - x = u by omega]
    exact mem_insert_self _ _
  rcases mem_union.mp hx with hx | hx
  · have := hb x hx
    refine ⟨by omega, by omega, ?_⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx)))
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have := hb t ht
    refine ⟨by omega, by omega, ?_⟩
    rw [show u + v - (u + v - t) = t by omega]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ht))

theorem card_Rf {m L : ℕ} : (Rf m L).card = 2 ^ (L - 1 - max m (L - m)) := by
  unfold Rf
  rw [card_image_of_injOn, card_powerset, Nat.card_Ioo]
  · congr 1
    omega
  intro T hT T' hT' h
  have key : ∀ S ∈ ((Ioo (max m (L - m)) L).powerset : Set (Finset ℕ)),
      ((insert m (insert L S)).erase m).erase L = S := by
    intro S hS
    have hS' := mem_powerset.mp hS
    ext x
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨h1, h2, h3 | h3 | h3⟩ <;> first | omega | exact h3
    · intro hx
      have := mem_Ioo.mp (hS' hx)
      exact ⟨by omega, by omega, Or.inr (Or.inr hx)⟩
  have h' := congrArg (fun X => (X.erase m).erase L) h
  simp only at h'
  rwa [key T hT, key T' hT'] at h'

theorem card_Pf {u v : ℕ} (huv : u ≤ v) : (Pf u v).card = 2 ^ ((v - u) / 2) := by
  unfold Pf
  rw [card_image_of_injOn, card_powerset]
  · congr 1
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · rw [show (u + u) / 2 = u by omega]
      simp
    · rw [filter_true_of_mem (fun x hx => by have := mem_Ioc.mp hx; omega), Nat.card_Ioc]
      omega
  intro T hT T' hT' h
  have key : ∀ S ∈ (((Ioc u ((u + v) / 2)).filter (· < v)).powerset : Set (Finset ℕ)),
      (insert u (insert v (S ∪ S.image (fun x => u + v - x)))).filter
        (fun x => u < x ∧ x ≤ (u + v) / 2 ∧ x < v) = S := by
    intro S hS
    have hS' := mem_powerset.mp hS
    have hb : ∀ x ∈ S, u < x ∧ x ≤ (u + v) / 2 ∧ x < v := by
      intro x hx
      have := mem_filter.mp (hS' hx)
      have := mem_Ioc.mp this.1
      omega
    ext x
    simp only [mem_filter, mem_insert, mem_union, mem_image]
    constructor
    · rintro ⟨h1 | h1 | h1 | ⟨t, ht, rfl⟩, h2⟩
      · omega
      · omega
      · exact h1
      · have := hb t ht
        have : t = u + v - t := by omega
        rw [← this]
        exact ht
    · intro hx
      exact ⟨Or.inr (Or.inr (Or.inl hx)), hb x hx⟩
  have h' := congrArg (fun X => X.filter (fun x => u < x ∧ x ≤ (u + v) / 2 ∧ x < v)) h
  simp only at h'
  rwa [key T hT, key T' hT'] at h'

theorem bset_eq (N : ℕ) :
    bset N = (Icc 1 N).biUnion fun L => (Ico 1 L).biUnion fun m => Rf m L := by
  classical
  ext S
  simp only [bset, mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨hsub, m, hm, L, hL, hmL, h⟩
    have hm1 := mem_Icc.mp (hsub hm)
    have hL1 := mem_Icc.mp (hsub hL)
    refine ⟨L, ⟨by omega, hL1.2⟩, m, ⟨hm1.1, hmL⟩, ?_⟩
    refine mem_image.mpr ⟨(S.erase m).erase L, mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      simp only [mem_erase] at hx
      have := h x hx.2.2
      exact mem_Ioo.mpr ⟨max_lt (by omega) (by omega), by omega⟩
    · rw [insert_erase (mem_erase.mpr ⟨by omega, hL⟩), insert_erase hm]
  · rintro ⟨L, hL, m, hm, hX⟩
    have := mem_Rf hX hm.2 hm.1
    refine ⟨?_, m, this.1, L, this.2.1, hm.2, this.2.2⟩
    intro x hx
    have := this.2.2 x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem aset_eq (N : ℕ) :
    aset N = (Icc 1 N).biUnion fun v => (Icc 1 v).biUnion fun u => Pf u v := by
  classical
  ext S
  simp only [aset, mem_filter, mem_powerset, mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨hsub, u, hu, v, hv, h⟩
    have hu1 := mem_Icc.mp (hsub hu)
    have hv1 := mem_Icc.mp (hsub hv)
    have huv := (h u hu).2.1
    refine ⟨v, hv1, u, ⟨hu1.1, huv⟩, ?_⟩
    refine mem_image.mpr ⟨S.filter (fun x => u < x ∧ x ≤ (u + v) / 2 ∧ x < v),
      mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      have := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨this.1, this.2.1⟩, this.2.2⟩
    · ext y
      simp only [mem_insert, mem_union, mem_image, mem_filter]
      constructor
      · rintro (rfl | rfl | ⟨hy, _⟩ | ⟨t, ⟨ht, _⟩, rfl⟩)
        · exact hu
        · exact hv
        · exact hy
        · exact (h t ht).2.2
      · intro hy
        have hb := h y hy
        by_cases h1 : y = u
        · exact Or.inl h1
        by_cases h2 : y = v
        · exact Or.inr (Or.inl h2)
        by_cases h3 : y ≤ (u + v) / 2
        · exact Or.inr (Or.inr (Or.inl ⟨hy, by omega, h3, by omega⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨u + v - y, ⟨hb.2.2, by omega, by omega, by omega⟩, by omega⟩))
  · rintro ⟨v, hv, u, hu, hX⟩
    have := mem_Pf hX hu.2
    refine ⟨?_, u, this.1, v, this.2.1, this.2.2⟩
    intro x hx
    have := this.2.2 x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem card_b (N : ℕ) :
    b N = ∑ L ∈ Icc 1 N, ∑ m ∈ Ico 1 L, 2 ^ (L - 1 - max m (L - m)) := by
  unfold b
  rw [bset_eq, card_biUnion]
  · refine sum_congr rfl fun L hL => ?_
    rw [card_biUnion]
    · exact sum_congr rfl fun m _ => card_Rf
    · intro m hm m' hm' hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro X h1 h2
      have a1 := mem_Rf h1 (mem_Ico.mp hm).2 (mem_Ico.mp hm).1
      have a2 := mem_Rf h2 (mem_Ico.mp hm').2 (mem_Ico.mp hm').1
      have := (a1.2.2 m' a2.1).1
      have := (a2.2.2 m a1.1).1
      omega
  · intro L hL L' hL' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro X h1 h2
    obtain ⟨m, hm, h1⟩ := mem_biUnion.mp h1
    obtain ⟨m', hm', h2⟩ := mem_biUnion.mp h2
    have a1 := mem_Rf h1 (mem_Ico.mp hm).2 (mem_Ico.mp hm).1
    have a2 := mem_Rf h2 (mem_Ico.mp hm').2 (mem_Ico.mp hm').1
    have := (a1.2.2 L' a2.2.1).2.1
    have := (a2.2.2 L a1.2.1).2.1
    omega

theorem card_a (N : ℕ) :
    a N = ∑ v ∈ Icc 1 N, ∑ u ∈ Icc 1 v, 2 ^ ((v - u) / 2) := by
  unfold a
  rw [aset_eq, card_biUnion]
  · refine sum_congr rfl fun v hv => ?_
    rw [card_biUnion]
    · exact sum_congr rfl fun u hu => card_Pf (mem_Icc.mp hu).2
    · intro u hu u' hu' hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro X h1 h2
      have a1 := mem_Pf h1 (mem_Icc.mp hu).2
      have a2 := mem_Pf h2 (mem_Icc.mp hu').2
      have := (a1.2.2 u' a2.1).1
      have := (a2.2.2 u a1.1).1
      omega
  · intro v hv v' hv' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro X h1 h2
    obtain ⟨u, hu, h1⟩ := mem_biUnion.mp h1
    obtain ⟨u', hu', h2⟩ := mem_biUnion.mp h2
    have a1 := mem_Pf h1 (mem_Icc.mp hu).2
    have a2 := mem_Pf h2 (mem_Icc.mp hu').2
    have := (a1.2.2 v' a2.2.1).2.1
    have := (a2.2.2 v a1.2.1).2.1
    omega

theorem inner (L : ℕ) :
    ∑ m ∈ Ico 1 (L + 1), 2 ^ (L + 1 - 1 - max m (L + 1 - m)) =
      ∑ u ∈ Icc 1 L, 2 ^ ((L - u) / 2) := by
  apply sum_nbij' (fun m => if 2 * m ≤ L + 1 then L + 2 - 2 * m else 2 * m - (L + 1))
    (fun u => if (u + L + 1) % 2 = 1 then (L + 2 - u) / 2 else (u + L + 1) / 2)
  · intro m hm
    simp only [mem_Ico, mem_Icc, coe_Ico, coe_Icc, Set.mem_Ico, Set.mem_Icc] at *
    split_ifs <;> omega
  · intro u hu
    simp only [mem_Ico, mem_Icc, coe_Ico, coe_Icc, Set.mem_Ico, Set.mem_Icc] at *
    split_ifs <;> omega
  · intro m hm
    simp only [mem_Ico, mem_Icc, coe_Ico, coe_Icc, Set.mem_Ico, Set.mem_Icc] at *
    split_ifs <;> omega
  · intro u hu
    simp only [mem_Ico, mem_Icc, coe_Ico, coe_Icc, Set.mem_Ico, Set.mem_Icc] at *
    split_ifs <;> omega
  · intro m hm
    simp only [mem_Ico] at hm
    congr 1
    rw [max_def]
    split_ifs <;> omega

theorem total (n : ℕ) :
    ∑ L ∈ Icc 1 (n + 1), ∑ m ∈ Ico 1 L, 2 ^ (L - 1 - max m (L - m)) =
      ∑ v ∈ Icc 1 n, ∑ u ∈ Icc 1 v, 2 ^ ((v - u) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
    rw [ih]
    conv_rhs => rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [inner]

end A053599Bij

theorem OMA.solution : OMA.R_oeis_a053599_R1.H3 := by
  intro n
  rw [A053599Bij.card_b, A053599Bij.card_a, A053599Bij.total]
