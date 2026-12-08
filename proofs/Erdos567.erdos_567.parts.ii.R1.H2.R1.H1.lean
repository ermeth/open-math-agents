import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1

/-!
# Erdos567.erdos_567.parts.ii.R1.H2.R1.H1

Take `C₀ = 252 = (10).choose 5`. A graph with no isolated vertex has an edge once it has a
vertex, so the host graph has at least 252 vertices. The Erdős–Szekeres bound
`r(s+1, t+1) ≤ (s+t).choose s` then gives a 6-clique, which contains `K_{3,3}`, or a
6-element independent set, into which any graph on at most 6 vertices embeds.
-/

namespace OMA.E567H1

theorem ram {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ m s t : ℕ, s + t = m → ∀ S : Finset V, (s + t).choose s ≤ S.card →
      (∃ K ⊆ S, K.card = s + 1 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∨
      (∃ I ⊆ S, I.card = t + 1 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) := by
  intro m
  induction m with
  | zero =>
    intro s t hm S hS
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by simpa using hS)
    left
    exact ⟨{v}, by simpa using hv, by simp, by simp⟩
  | succ m ih =>
    intro s t hm S hS
    have hpos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · left; exact ⟨{v}, by simpa using hv, by simp, by simp⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; exact ⟨{v}, by simpa using hv, by simp, by simp⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    set N := (S.erase v).filter (G.Adj v)
    set M := (S.erase v).filter (fun x => ¬ G.Adj v x)
    have hNM : N.card + M.card = S.card - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    have hp : (s + 1 + (t + 1)).choose (s + 1) =
        (s + t + 1).choose s + (s + t + 1).choose (s + 1) := by
      rw [show s + 1 + (t + 1) = (s + t + 1) + 1 by omega, Nat.choose_succ_succ]
    have hNS : N ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
    have hMS : M ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
    have hvN : v ∉ N := fun h => by simp [N] at h
    have hvM : v ∉ M := fun h => by simp [M] at h
    by_cases hc : (s + (t + 1)).choose s ≤ N.card
    · rcases ih s (t + 1) (by omega) N hc with ⟨K, hK, hc', hadj⟩ | ⟨I, hI, hc', hadj⟩
      · left
        refine ⟨insert v K, Finset.insert_subset hv (hK.trans hNS), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (fun h => hvN (hK h)), hc']
        · intro x hx y hy hxy
          have hvx : ∀ z ∈ K, G.Adj v z := fun z hz => (Finset.mem_filter.mp (hK hz)).2
          rcases Finset.mem_insert.mp hx with h1 | h1 <;>
            rcases Finset.mem_insert.mp hy with h2 | h2
          · exact absurd (h1.trans h2.symm) hxy
          · rw [h1]; exact hvx y h2
          · rw [h2]; exact (hvx x h1).symm
          · exact hadj x h1 y h2 hxy
      · right; exact ⟨I, hI.trans hNS, hc', hadj⟩
    · have hc2 : (s + 1 + t).choose (s + 1) ≤ M.card := by
        rw [show s + 1 + t = s + t + 1 by omega]
        rw [show s + (t + 1) = s + t + 1 by omega] at hc
        omega
      rcases ih (s + 1) t (by omega) M hc2 with ⟨K, hK, hc', hadj⟩ | ⟨I, hI, hc', hadj⟩
      · left; exact ⟨K, hK.trans hMS, hc', hadj⟩
      · right
        refine ⟨insert v I, Finset.insert_subset hv (hI.trans hMS), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (fun h => hvM (hI h)), hc']
        · intro x hx y hy hxy
          have hvx : ∀ z ∈ I, ¬ G.Adj v z := fun z hz => (Finset.mem_filter.mp (hI hz)).2
          rcases Finset.mem_insert.mp hx with h1 | h1 <;>
            rcases Finset.mem_insert.mp hy with h2 | h2
          · exact absurd (h1.trans h2.symm) hxy
          · rw [h1]; exact hvx y h2
          · rw [h2]; exact fun h => hvx x h1 h.symm
          · exact hadj x h1 y h2 hxy

theorem key (n N : ℕ) (hn : n ≤ 6) (hN : 252 ≤ N) (H : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin N)) :
    (∃ a b : Fin 3 → Fin N,
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)) := by
  classical
  have h252 : (5 + 5).choose 5 ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have : (5 + 5).choose 5 = 252 := by decide
    omega
  rcases ram C _ 5 5 rfl Finset.univ h252 with ⟨K, -, hK, hadj⟩ | ⟨I, -, hI, hadj⟩
  · left
    let f := K.orderEmbOfFin hK
    refine ⟨fun i => f ⟨i, by omega⟩, fun j => f ⟨j + 3, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro i j h
      have := f.injective h
      simp only [Fin.ext_iff] at this
      exact Fin.ext this
    · intro i j h
      have := f.injective h
      simp only [Fin.ext_iff] at this
      exact Fin.ext (by omega)
    · intro i j h
      have := f.injective h
      simp only [Fin.ext_iff] at this
      omega
    · intro i j
      refine hadj _ (K.orderEmbOfFin_mem hK _) _ (K.orderEmbOfFin_mem hK _) ?_
      intro h
      have := f.injective h
      simp only [Fin.ext_iff] at this
      omega
  · right
    let f := I.orderEmbOfFin hI
    refine ⟨fun u => f ⟨u, by omega⟩, ?_, ?_⟩
    · intro u v h
      have := f.injective h
      simp only [Fin.ext_iff] at this
      exact Fin.ext this
    · intro u v huv
      refine hadj _ (I.orderEmbOfFin_mem hI _) _ (I.orderEmbOfFin_mem hI _) ?_
      intro h
      have := f.injective h
      simp only [Fin.ext_iff] at this
      exact H.ne_of_adj huv (Fin.ext this)

end OMA.E567H1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1.H1 := by
  refine ⟨252, by norm_num, ?_⟩
  intro n hn H hH C
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · right
    exact ⟨Fin.elim0, fun a => a.elim0, fun u => u.elim0⟩
  · apply OMA.E567H1.key n _ hn _ H C
    apply Nat.le_mul_of_pos_right
    apply Finset.card_pos.mpr
    obtain ⟨w, hw⟩ := hH ⟨0, hpos⟩
    by_cases h : (⟨0, hpos⟩ : Fin n) < w
    · exact ⟨(⟨0, hpos⟩, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hw⟩⟩
    · have hne : w ≠ ⟨0, hpos⟩ := (H.ne_of_adj hw).symm
      exact ⟨(w, ⟨0, hpos⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp h) hne, hw.symm⟩⟩
