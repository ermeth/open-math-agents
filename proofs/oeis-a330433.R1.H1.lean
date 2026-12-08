import OMAReductions.R_oeis_a330433_R1

/-!
# oeis-a330433.R1.H1

For every even `n` in `6..1000` a prime `p` with `n < 4 p`, `2 p ≤ n` and `n - p` prime is
found by a search in the kernel; primality is certified by trial division.
-/

namespace OMA.A330433R1H1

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

/-- Trial division by odd numbers: `td p fuel d` (for odd `d`) is true when no odd `m` with
`d ≤ m`, `m * m ≤ p` divides `p`. -/
def td (p : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false)
    (fun _ r d => cond (Nat.blt p (d * d)) true (!(p % d == 0) && r (d + 2))) fuel

theorem td_spec (p : ℕ) : ∀ fuel d, td p fuel d = true → d % 2 = 1 →
    ∀ m, d ≤ m → m % 2 = 1 → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h hd m hm hmo hmp hdvd
    have h' : (Nat.blt p (d * d) || (!(p % d == 0) && td p f (d + 2))) = true := by
      have : td p (f + 1) d = cond (Nat.blt p (d * d)) true (!(p % d == 0) && td p f (d + 2)) := rfl
      rw [this] at h
      cases hb : Nat.blt p (d * d) <;> simp_all
    rcases Bool.or_eq_true_iff.mp h' with h1 | h1
    · have := Nat.blt_eq.mp h1
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · have h2 := Bool.and_eq_true_iff.mp h1
      rcases Nat.eq_or_lt_of_le hm with e | e
      · subst e
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at h2
      · exact ih (d + 2) h2.2 (by omega) m (by omega) hmo hmp hdvd

/-- Primality by trial division by odd numbers up to 513 (enough below 2^18). -/
def pr (p : ℕ) : Bool := p == 2 || (Nat.blt 2 p && p % 2 == 1 && td p 256 3)

theorem pr_spec (p : ℕ) (h : pr p = true) : p.Prime := by
  simp only [pr, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with h | ⟨⟨hp, hodd⟩, htd⟩
  · subst h; exact Nat.prime_two
  have nd := td_spec p 256 3 htd rfl
  rw [Nat.prime_def_minFac]
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hnp : ¬ p.Prime := fun hpr => hne hpr.minFac_eq
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hdv := Nat.minFac_dvd p
  have hmo : p.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with e | e
    · rw [e] at hdv; omega
    · exact e
  have h3 : 3 ≤ p.minFac := by have := hmp.two_le; omega
  exact nd p.minFac h3 hmo (by nlinarith) hdv


/-- `anyb n f` is true when `f a` holds for some `a < n`. -/
def anyb (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec false (fun i r => r || f i) n

theorem anyb_spec {n : ℕ} {f : ℕ → Bool} (h : anyb n f = true) : ∃ a < n, f a = true := by
  induction n with
  | zero => simp [anyb] at h
  | succ k ih =>
    have h' : anyb k f = true ∨ f k = true := by simpa [anyb] using h
    rcases h' with h1 | h1
    · obtain ⟨a, ha, hfa⟩ := ih h1; exact ⟨a, by omega, hfa⟩
    · exact ⟨k, by omega, h1⟩

/-- Some `p ≤ 500` works for `n = 6 + 2 * i`. -/
def g (i : ℕ) : Bool :=
  anyb 501 (fun p => Nat.ble (2 * p) (6 + 2 * i) && Nat.blt (6 + 2 * i) (4 * p) &&
    pr p && pr (6 + 2 * i - p))

set_option maxRecDepth 100000 in
theorem all_ok : allb 498 g = true := by decide +kernel

end OMA.A330433R1H1

open OMA.A330433R1H1 in
theorem OMA.solution : OMA.R_oeis_a330433_R1.H1 := by
  intro n h1 h2 he
  obtain ⟨k, hk⟩ := he
  have hg := allb_spec all_ok ((n - 6) / 2) (by omega)
  unfold g at hg
  rw [show 6 + 2 * ((n - 6) / 2) = n by omega] at hg
  obtain ⟨p, -, hp⟩ := anyb_spec hg
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hp
  obtain ⟨⟨⟨h2p, h4p⟩, pp⟩, pq⟩ := hp
  exact ⟨p, n - p, pr_spec p pp, pr_spec _ pq, by omega, by omega, h4p⟩
