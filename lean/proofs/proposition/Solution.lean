import Target

private def psi (n : ℕ) : ℕ :=
  n.primeFactors.prod fun p => p ^ (n.factorization p - 1) * (p + 1)

private theorem psi_mul {a b : ℕ} (h : a.Coprime b) : psi (a * b) = psi a * psi b := by
  unfold psi
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_left h (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_right h (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]

private def bound (x : ℝ) := (x - 1) * (x + 1) ^ 2

private theorem bound_mul {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    bound (x * y) ≤ bound x * bound y := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le hy
  apply sub_nonneg.mp
  unfold bound
  ring_nf
  positivity

private theorem bound_power {p s : ℝ} (hp : 2 ≤ p) (hs : 1 ≤ s) :
    bound (s * p) ≤ s ^ 2 * (p + 1) * (p ^ 2 * s - 1) := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hp
  obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le hs
  apply sub_nonneg.mp
  unfold bound
  ring_nf
  positivity

private def productValue (n : ℕ) : ℝ :=
  (n.totient : ℝ) * (psi n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)

private theorem product_power (p k : ℕ) (hp : p.Prime) :
    bound ((p : ℝ) ^ (k + 1)) ≤ productValue (p ^ (k + 1)) := by
  have hpsi : psi (p ^ (k + 1)) = p ^ k * (p + 1) := by
    simp only [psi, Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, Finset.prod_singleton,
      Nat.factorization_pow_self hp, Nat.add_sub_cancel]
  rw [productValue, Nat.totient_prime_pow_succ hp, hpsi, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast [Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p)]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 1 ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
  calc
    _ ≤ ((p : ℝ) ^ k) ^ 2 * (p + 1) * (p ^ 2 * p ^ k - 1) := by
      simpa only [pow_succ] using bound_power hp' hs
    _ = _ := by
      have hg := geom_sum_mul (p : ℝ) (k + 1 + 1)
      simp only [pow_succ] at hg
      linear_combination -((p : ℝ) ^ k) ^ 2 * (p + 1) * hg

private theorem product_bound (n : ℕ) : 2 ≤ n → bound n ≤ productValue n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      intro _
      simpa only [Nat.cast_pow] using product_power p k hp
  | coprime a b ha hb hab ia ib =>
    intro _
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hprod : productValue (a * b) = productValue a * productValue b := by
      simp only [productValue, Nat.totient_mul hab, psi_mul hab,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul]
      ring
    rw [Nat.cast_mul, hprod]
    apply (bound_mul ha' hb').trans
    apply mul_le_mul (ia ha) (ib hb)
    · unfold bound
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · unfold productValue
      positivity

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have h := product_bound n hn
  unfold bound productValue psi at h
  dsimp
  linarith only [h]
