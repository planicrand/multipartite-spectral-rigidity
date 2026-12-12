import Conjecture20.DirectCharpoly

theorem Matrix.eval_charpoly {n : Nat} (M : Matrix (Fin n) (Fin n) ℝ) :
    Polynomial.eval 0 M.charpoly = (-M).det := by
  rw [Matrix.charpoly, Matrix.eval_det, Matrix.matPolyEquiv_charmatrix]
  simp
