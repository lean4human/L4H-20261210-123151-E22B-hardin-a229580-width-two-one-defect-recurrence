import Mathlib

/-- The horizontal bond in a row of width two. -/
def hardinA229580Horizontal : Finset (Fin 2 × Fin 2) :=
  Finset.univ.image fun j : Fin 1 => (j.castSucc, j.succ)

/-- The bond from the right cell of one row to the left cell of the next row. -/
def hardinA229580Antidiagonal : Finset (Fin 2 × Fin 2) :=
  Finset.univ.image fun j : Fin 1 => (j.succ, j.castSucc)

/-- Count the bonds whose two cells have the same colour. -/
def hardinA229580BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Fin k → Fin q) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

/-- Add the cross-row bond count and the new row's horizontal bond count. -/
def hardinA229580TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    hardinA229580BondDefects V r t + hardinA229580BondDefects H t t +
      hardinA229580TailDefects H V t ts

def hardinA229580Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs => hardinA229580BondDefects H r r + hardinA229580TailDefects H V r rs

/-- Every smaller colour has already occurred at an earlier row-major position. -/
def hardinA229580Normal {n : ℕ} (A : Fin n × Fin 2 → Fin 3) : Prop :=
  ∀ (i : Fin n × Fin 2) (b : Fin 3), b < A i →
    ∃ j : Fin n × Fin 2, finProdFinEquiv j < finProdFinEquiv i ∧ A j = b

private instance {n : ℕ} (A : Fin n × Fin 2 → Fin 3) :
    Decidable (hardinA229580Normal A) := by
  unfold hardinA229580Normal
  infer_instance

/-- The number of row-major normalized width-two arrays with one defect. -/
def hardinA229580Count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Fin n × Fin 2 → Fin 3 =>
    hardinA229580Defects hardinA229580Horizontal hardinA229580Antidiagonal
      (List.ofFn fun i j => A (i, j)) = 1 ∧ hardinA229580Normal A).card

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardinA229580Count (n + 4) : ℤ) =
      8 * (hardinA229580Count (n + 3) : ℤ) - 16 * (hardinA229580Count (n + 2) : ℤ)
