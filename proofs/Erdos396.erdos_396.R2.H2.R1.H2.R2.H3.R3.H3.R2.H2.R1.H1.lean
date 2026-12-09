import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2_H2_R1

open Finset

namespace OMA.E396D

/-- Digits of `s` in base `p`, positions `0..d-1`, all below `p/2`. -/
lemma card_small (p : ℕ) (hp : 0 < p) : ∀ d : ℕ,
    ((range (p ^ d)).filter (fun s => ∀ j < d, 2 * ((s / p ^ j) % p) < p)).card ≤ ((p + 1) / 2) ^ d := by
  classical
  intro d
  induction d with
  | zero =>
    calc _ ≤ (range (p ^ 0)).card := card_filter_le _ _
      _ = _ := by simp
  | succ d ih =>
    have hc : ((range p).filter (fun x => 2 * x < p)).card = (p + 1) / 2 := by
      have : (range p).filter (fun x => 2 * x < p) = range ((p + 1) / 2) := by
        ext x; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
    calc _ ≤ (((range p).filter (fun x => 2 * x < p)) ×ˢ
          ((range (p ^ d)).filter (fun s => ∀ j < d, 2 * ((s / p ^ j) % p) < p))).card := by
          apply card_le_card_of_injOn (fun s => (s % p, s / p))
          · intro s hs
            simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hs
            obtain ⟨hs1, hs2⟩ := hs
            simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq, mem_range]
            refine ⟨⟨Nat.mod_lt _ hp, by simpa using hs2 0 (by omega)⟩, ?_, ?_⟩
            · rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]; exact hs1
            · intro j hj
              have := hs2 (j + 1) (by omega)
              rwa [Nat.div_div_eq_div_mul, ← pow_succ']
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, h.1, h.2]
      _ = (p + 1) / 2 * ((range (p ^ d)).filter (fun s => ∀ j < d, 2 * ((s / p ^ j) % p) < p)).card := by
          rw [card_product, hc]
      _ ≤ (p + 1) / 2 * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ']

lemma digit_mod {p d j x : ℕ} (hj : j < d) :
    ((x % p ^ (d + 1)) / p / p ^ j) % p = (x / p / p ^ j) % p := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← pow_succ]; exact pow_dvd_pow p (by omega)

end OMA.E396D

open OMA.E396D in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2_H2_R1.H1 := by
  classical
  intro M T i p d hi hp hcop hT
  intro F
  set Q := p ^ (d + 1) with hQ
  have hp0 : 0 < p := hp.pos
  have hQ0 : 0 < Q := by positivity
  have hQcop : Q.Coprime M := Nat.Coprime.pow_left _ hcop
  set R := (range Q).filter (fun r => p ∣ r ∧ ∀ j < d, 2 * ((r / p / p ^ j) % p) < p) with hR
  set m : ℕ → ℕ := fun t => M * (t + 1) - 1 - i with hm
  -- injection of F into blocks × good residues
  have hF : F.card ≤ (T / Q + 1) * R.card := by
    rw [← card_range (T / Q + 1), ← card_product]
    apply card_le_card_of_injOn (fun t => (t / Q, m t % Q))
    · intro t ht
      have ht' := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨htT, hdv, hdig⟩ := ht'
      rw [mem_range] at htT
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range, hR, mem_filter]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right htT.le), Nat.mod_lt _ hQ0,
        (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr hdv, ?_⟩
      intro j hj
      rw [digit_mod hj]; exact hdig j hj
    · have key : ∀ a b, a ∈ (F : Set ℕ) → b ∈ (F : Set ℕ) → a ≤ b →
          (a / Q, m a % Q) = (b / Q, m b % Q) → a = b := by
        intro a b _ _ hab h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hma : m a ≤ m b := by
          simp only [hm]
          have : M * (a + 1) ≤ M * (b + 1) := Nat.mul_le_mul_left M (by omega)
          omega
        have hdiff : m b - m a = M * (b - a) := by
          simp only [hm]
          have h3 : M * a ≤ M * b := Nat.mul_le_mul_left M hab
          have h4 : M ≤ M * (a + 1) := Nat.le_mul_of_pos_right M (by omega)
          rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, mul_one]; omega
        have hd : Q ∣ M * (b - a) := by
          rw [← hdiff]; exact (Nat.modEq_iff_dvd' hma).mp h2
        have hd2 : Q ∣ b - a := hQcop.dvd_of_dvd_mul_left hd
        have hlt : b - a < Q := by
          have e1 := Nat.div_add_mod a Q
          have e2 := Nat.div_add_mod b Q
          have e3 := Nat.mod_lt a hQ0
          have e4 := Nat.mod_lt b hQ0
          rw [h1] at e1
          omega
        have := Nat.eq_zero_of_dvd_of_lt hd2 hlt
        omega
      intro a ha b hb h
      rcases le_total a b with hab | hab
      · exact key a b ha hb hab h
      · exact (key b a hb ha hab h.symm).symm
  -- count of good residues
  have hRc : R.card ≤ ((p + 1) / 2) ^ d := by
    refine le_trans ?_ (card_small p hp0 d)
    apply card_le_card_of_injOn (fun r => r / p)
    · intro r hr
      simp only [hR, coe_filter, Set.mem_setOf_eq, mem_range] at hr
      obtain ⟨hr1, hr2, hr3⟩ := hr
      simp only [coe_filter, Set.mem_setOf_eq, mem_range]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact hr1
      · exact hr3 j hj
    · intro a ha b hb h
      simp only [hR, coe_filter, Set.mem_setOf_eq] at ha hb
      simp only at h
      rw [← Nat.div_mul_cancel ha.2.1, ← Nat.div_mul_cancel hb.2.1, h]
  -- arithmetic
  have hA : 1 ≤ T / Q := (Nat.le_div_iff_mul_le hQ0).mpr (by simpa using hT)
  have hAQ : T / Q * Q ≤ T := Nat.div_mul_le_self T Q
  have hcard : (F.card : ℚ) ≤ 2 * (T / Q : ℕ) * (((p + 1) / 2 : ℕ) : ℚ) ^ d := by
    have h1 : F.card ≤ 2 * (T / Q) * ((p + 1) / 2) ^ d :=
      hF.trans (by nlinarith [Nat.mul_le_mul_left (T / Q + 1) hRc])
    exact_mod_cast h1
  have hc : (((p + 1) / 2 : ℕ) : ℚ) ≤ 2 / 3 * p := by
    have : 3 * ((p + 1) / 2) ≤ 2 * p := by have := hp.two_le; omega
    have : (3 : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) ≤ 2 * p := by exact_mod_cast this
    linarith
  have hcd : (((p + 1) / 2 : ℕ) : ℚ) ^ d ≤ (2 / 3 : ℚ) ^ d * (p : ℚ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hc d
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp0
  have hAQq : ((T / Q : ℕ) : ℚ) * (p : ℚ) ^ d * p ≤ T := by
    have : ((T / Q : ℕ) : ℚ) * (Q : ℚ) ≤ T := by exact_mod_cast hAQ
    simpa [hQ, pow_succ, mul_assoc] using this
  rw [le_div_iff₀ hpq]
  calc (F.card : ℚ) * p ≤ 2 * (T / Q : ℕ) * (((p + 1) / 2 : ℕ) : ℚ) ^ d * p := by gcongr
    _ ≤ 2 * (T / Q : ℕ) * ((2 / 3 : ℚ) ^ d * (p : ℚ) ^ d) * p := by gcongr
    _ = 2 * (2 / 3 : ℚ) ^ d * (((T / Q : ℕ) : ℚ) * (p : ℚ) ^ d * p) := by ring
    _ ≤ 2 * (2 / 3 : ℚ) ^ d * T := by gcongr
    _ = 2 * T * (2 / 3 : ℚ) ^ d := by ring
