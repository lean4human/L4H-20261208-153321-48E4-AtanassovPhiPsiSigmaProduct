import Mathlib

def wishpool_target_prop : Prop := (
∀ n : ℕ, 2 ≤ n →
  let a : ℝ := Nat.totient n
  let b : ℝ := (n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ)
  let c : ℝ := ArithmeticFunction.sigma 1 n
  let N : ℝ := n
  a * b * c ≥ N ^ 3 + N ^ 2 - N - 1
)
