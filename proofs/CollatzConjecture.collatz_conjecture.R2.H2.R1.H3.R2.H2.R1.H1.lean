import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

/-!
# CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H1

Every `n` in `10000 ≤ n < 32768` passing the residue filters has at least 148 even terms among
its first 240 Collatz iterates. The count is computed in the kernel with a structurally
recursive copy of the Collatz step.
-/

open CollatzConjecture

namespace OMA.CollatzR1H1

/-- The Collatz step, with a `Bool` test. -/
def st (n : ℕ) : ℕ := cond (n % 2 == 0) (n / 2) (3 * n + 1)

theorem st_eq (n : ℕ) : collatzStep n = st n := by
  unfold collatzStep st
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [he, h]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hb : (n % 2 == 0) = false := by simpa using h
    simp [he, hb]

/-- `cnt m n` counts the even terms among the first `m` iterates of `n`. -/
def cnt : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ r n => cond (n % 2 == 0) 1 0 + r (st n))

theorem cnt_eq : ∀ m n : ℕ,
    ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card = cnt m n := by
  intro m
  induction m with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    have h2 := ih (collatzStep n)
    rw [Finset.card_filter] at h2 ⊢
    rw [Finset.sum_range_succ']
    have e : (∑ i ∈ Finset.range k, if collatzStep^[i + 1] n % 2 = 0 then 1 else 0) =
        ∑ i ∈ Finset.range k, if collatzStep^[i] (collatzStep n) % 2 = 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply]
    rw [e, h2]
    show _ = cond (n % 2 == 0) 1 0 + cnt k (st n)
    rw [st_eq, Function.iterate_zero_apply]
    by_cases h : n % 2 = 0
    · simp [h, Nat.add_comm]
    · have hb : (n % 2 == 0) = false := by simpa using h
      simp [h, hb, Nat.add_comm]

/-- `allb n f` checks `f i` for every `i < n`. -/
def allb (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i r => r && f i) n

theorem allb_spec {n : ℕ} {f : ℕ → Bool} (h : allb n f = true) : ∀ a < n, f a = true := by
  induction n with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    have h' : allb k f = true ∧ f k = true := by simpa [allb] using h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | h1
    · exact ih h'.1 a h1
    · exact h1 ▸ h'.2

/-- The admitted residues modulo 1024. -/
def R : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

/-- The excluded residues modulo 4096. -/
def X : List ℕ := [231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063]

/-- The check for one `n`. -/
def f (n : ℕ) : Bool :=
  !(R.contains (n % 1024)) || X.contains (n % 4096) || n % 3 == 2 ||
    Nat.ble (27 * 240) (44 * cnt 240 n)

set_option maxRecDepth 100000 in
theorem k0 : allb 5692 (fun i => f (10000 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k1 : allb 5692 (fun i => f (15692 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k2 : allb 5692 (fun i => f (21384 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k3 : allb 5692 (fun i => f (27076 + i)) = true := by decide +kernel

theorem f_ok (n : ℕ) (h1 : 10000 ≤ n) (h2 : n < 32768) : f n = true := by
  by_cases c0 : n < 15692
  · have := allb_spec k0 (n - 10000) (by omega)
    rwa [show 10000 + (n - 10000) = n by omega] at this
  by_cases c1 : n < 21384
  · have := allb_spec k1 (n - 15692) (by omega)
    rwa [show 15692 + (n - 15692) = n by omega] at this
  by_cases c2 : n < 27076
  · have := allb_spec k2 (n - 21384) (by omega)
    rwa [show 21384 + (n - 21384) = n by omega] at this
  by_cases c3 : n < 32768
  · have := allb_spec k3 (n - 27076) (by omega)
    rwa [show 27076 + (n - 27076) = n by omega] at this
  omega

end OMA.CollatzR1H1

open OMA.CollatzR1H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H1 := by
  intro n h1 h2 hR hX h3
  have hf := f_ok n h1 h2
  unfold f at hf
  rw [cnt_eq]
  have hR' : R.contains (n % 1024) = true := List.elem_iff.mpr hR
  have hX' : X.contains (n % 4096) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hX (List.elem_iff.mp h)
  have h3' : (n % 3 == 2) = false := by simpa using h3
  simp only [hR', hX', h3', Bool.not_true, Bool.false_or] at hf
  exact Nat.le_of_ble_eq_true hf
