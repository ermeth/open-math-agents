import OMAReductions.R_oeis_a346211_R1

/-!
# oeis-a346211.R1.H1

The Kempner values `K m` for `m ≤ 61`, each pinned down by a factorial-divisibility check in the
kernel; consecutive values then differ by inspection.
-/

namespace OMA.A346211R1H1

open OMA.S_oeis_a346211

theorem kval (m v : ℕ) (h1 : 0 < v ∧ m ∣ v.factorial)
    (h2 : ∀ k, k < v → 0 < k → ¬ m ∣ k.factorial) : K m = v := by
  unfold K
  apply le_antisymm (Nat.sInf_le h1)
  by_contra hlt
  push_neg at hlt
  have hm := Nat.sInf_mem (⟨v, h1⟩ : ∃ k, k ∈ {k | 0 < k ∧ m ∣ k.factorial})
  exact h2 _ hlt hm.1 hm.2

theorem k1 : K 1 = 1 := kval 1 1 (by decide +kernel) (by decide +kernel)

theorem k2 : K 2 = 2 := kval 2 2 (by decide +kernel) (by decide +kernel)

theorem k3 : K 3 = 3 := kval 3 3 (by decide +kernel) (by decide +kernel)

theorem k4 : K 4 = 4 := kval 4 4 (by decide +kernel) (by decide +kernel)

theorem k5 : K 5 = 5 := kval 5 5 (by decide +kernel) (by decide +kernel)

theorem k6 : K 6 = 3 := kval 6 3 (by decide +kernel) (by decide +kernel)

theorem k7 : K 7 = 7 := kval 7 7 (by decide +kernel) (by decide +kernel)

theorem k8 : K 8 = 4 := kval 8 4 (by decide +kernel) (by decide +kernel)

theorem k9 : K 9 = 6 := kval 9 6 (by decide +kernel) (by decide +kernel)

theorem k10 : K 10 = 5 := kval 10 5 (by decide +kernel) (by decide +kernel)

theorem k11 : K 11 = 11 := kval 11 11 (by decide +kernel) (by decide +kernel)

theorem k12 : K 12 = 4 := kval 12 4 (by decide +kernel) (by decide +kernel)

theorem k13 : K 13 = 13 := kval 13 13 (by decide +kernel) (by decide +kernel)

theorem k14 : K 14 = 7 := kval 14 7 (by decide +kernel) (by decide +kernel)

theorem k15 : K 15 = 5 := kval 15 5 (by decide +kernel) (by decide +kernel)

theorem k16 : K 16 = 6 := kval 16 6 (by decide +kernel) (by decide +kernel)

theorem k17 : K 17 = 17 := kval 17 17 (by decide +kernel) (by decide +kernel)

theorem k18 : K 18 = 6 := kval 18 6 (by decide +kernel) (by decide +kernel)

theorem k19 : K 19 = 19 := kval 19 19 (by decide +kernel) (by decide +kernel)

theorem k20 : K 20 = 5 := kval 20 5 (by decide +kernel) (by decide +kernel)

theorem k21 : K 21 = 7 := kval 21 7 (by decide +kernel) (by decide +kernel)

theorem k22 : K 22 = 11 := kval 22 11 (by decide +kernel) (by decide +kernel)

theorem k23 : K 23 = 23 := kval 23 23 (by decide +kernel) (by decide +kernel)

theorem k24 : K 24 = 4 := kval 24 4 (by decide +kernel) (by decide +kernel)

theorem k25 : K 25 = 10 := kval 25 10 (by decide +kernel) (by decide +kernel)

theorem k26 : K 26 = 13 := kval 26 13 (by decide +kernel) (by decide +kernel)

theorem k27 : K 27 = 9 := kval 27 9 (by decide +kernel) (by decide +kernel)

theorem k28 : K 28 = 7 := kval 28 7 (by decide +kernel) (by decide +kernel)

theorem k29 : K 29 = 29 := kval 29 29 (by decide +kernel) (by decide +kernel)

theorem k30 : K 30 = 5 := kval 30 5 (by decide +kernel) (by decide +kernel)

theorem k31 : K 31 = 31 := kval 31 31 (by decide +kernel) (by decide +kernel)

theorem k32 : K 32 = 8 := kval 32 8 (by decide +kernel) (by decide +kernel)

theorem k33 : K 33 = 11 := kval 33 11 (by decide +kernel) (by decide +kernel)

theorem k34 : K 34 = 17 := kval 34 17 (by decide +kernel) (by decide +kernel)

theorem k35 : K 35 = 7 := kval 35 7 (by decide +kernel) (by decide +kernel)

theorem k36 : K 36 = 6 := kval 36 6 (by decide +kernel) (by decide +kernel)

theorem k37 : K 37 = 37 := kval 37 37 (by decide +kernel) (by decide +kernel)

theorem k38 : K 38 = 19 := kval 38 19 (by decide +kernel) (by decide +kernel)

theorem k39 : K 39 = 13 := kval 39 13 (by decide +kernel) (by decide +kernel)

theorem k40 : K 40 = 5 := kval 40 5 (by decide +kernel) (by decide +kernel)

theorem k41 : K 41 = 41 := kval 41 41 (by decide +kernel) (by decide +kernel)

theorem k42 : K 42 = 7 := kval 42 7 (by decide +kernel) (by decide +kernel)

theorem k43 : K 43 = 43 := kval 43 43 (by decide +kernel) (by decide +kernel)

theorem k44 : K 44 = 11 := kval 44 11 (by decide +kernel) (by decide +kernel)

theorem k45 : K 45 = 6 := kval 45 6 (by decide +kernel) (by decide +kernel)

theorem k46 : K 46 = 23 := kval 46 23 (by decide +kernel) (by decide +kernel)

theorem k47 : K 47 = 47 := kval 47 47 (by decide +kernel) (by decide +kernel)

theorem k48 : K 48 = 6 := kval 48 6 (by decide +kernel) (by decide +kernel)

theorem k49 : K 49 = 14 := kval 49 14 (by decide +kernel) (by decide +kernel)

theorem k50 : K 50 = 10 := kval 50 10 (by decide +kernel) (by decide +kernel)

theorem k51 : K 51 = 17 := kval 51 17 (by decide +kernel) (by decide +kernel)

theorem k52 : K 52 = 13 := kval 52 13 (by decide +kernel) (by decide +kernel)

theorem k53 : K 53 = 53 := kval 53 53 (by decide +kernel) (by decide +kernel)

theorem k54 : K 54 = 9 := kval 54 9 (by decide +kernel) (by decide +kernel)

theorem k55 : K 55 = 11 := kval 55 11 (by decide +kernel) (by decide +kernel)

theorem k56 : K 56 = 7 := kval 56 7 (by decide +kernel) (by decide +kernel)

theorem k57 : K 57 = 19 := kval 57 19 (by decide +kernel) (by decide +kernel)

theorem k58 : K 58 = 29 := kval 58 29 (by decide +kernel) (by decide +kernel)

theorem k59 : K 59 = 59 := kval 59 59 (by decide +kernel) (by decide +kernel)

theorem k60 : K 60 = 5 := kval 60 5 (by decide +kernel) (by decide +kernel)

theorem k61 : K 61 = 61 := kval 61 61 (by decide +kernel) (by decide +kernel)

end OMA.A346211R1H1

open OMA.S_oeis_a346211 OMA.A346211R1H1 in
theorem OMA.solution : OMA.R_oeis_a346211_R1.H1 := by
  intro m h1 h2
  interval_cases m <;> simp only [Nat.reduceAdd, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61] <;> decide
