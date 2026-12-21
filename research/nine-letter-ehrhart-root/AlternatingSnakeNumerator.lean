import SnakeWordPolynomial

open Polynomial SnakeOrderCounting

def alternatingSnakeWord : List Bool := [true, false, true, false, true, false, true, false, true]

def alternatingSnakeTags (i : Fin 9) : Bool := alternatingSnakeWord[i.val]'(by
  simp [alternatingSnakeWord])

theorem ofFn_alternatingSnakeTags : List.ofFn alternatingSnakeTags = alternatingSnakeWord := by
  decide

theorem alternatingSnake_numerator_table :
    snakeWordPolynomial alternatingSnakeWord =
      1 + C 19*X + C 145*X^2 + C 575*X^3 + C 1289*X^4 + C 1683*X^5 +
        C 1289*X^6 + C 575*X^7 + C 145*X^8 + C 19*X^9 + X^10 := by
  have h1 : snakeWordPolynomial [true] = narayanaRec 2 :=
    word_poly_of_constant [true] true (by decide)
  have h2 : snakeWordPolynomial [true, false] =
      narayanaRec 1 * snakeWordPolynomial [true] +
        narayanaG 1 * (X * snakeWordPolynomial []) :=
    snakeWordPoly_cut [true, false] ⟨1, by decide⟩ false
      (by decide) (by decide) (by decide)
  have h3 : snakeWordPolynomial [true, false, true] =
      narayanaRec 1 * snakeWordPolynomial [true, false] +
        narayanaG 1 * (X * snakeWordPolynomial [true]) :=
    snakeWordPoly_cut [true, false, true] ⟨2, by decide⟩ true
      (by decide) (by decide) (by decide)
  have h4 : snakeWordPolynomial [true, false, true, false] =
      narayanaRec 1 * snakeWordPolynomial [true, false, true] +
        narayanaG 1 * (X * snakeWordPolynomial [true, false]) :=
    snakeWordPoly_cut [true, false, true, false] ⟨3, by decide⟩ false
      (by decide) (by decide) (by decide)
  have h5 : snakeWordPolynomial [true, false, true, false, true] =
      narayanaRec 1 * snakeWordPolynomial [true, false, true, false] +
        narayanaG 1 * (X * snakeWordPolynomial [true, false, true]) :=
    snakeWordPoly_cut [true, false, true, false, true] ⟨4, by decide⟩ true
      (by decide) (by decide) (by decide)
  have h6 : snakeWordPolynomial [true, false, true, false, true, false] =
      narayanaRec 1 * snakeWordPolynomial [true, false, true, false, true] +
        narayanaG 1 * (X * snakeWordPolynomial [true, false, true, false]) :=
    snakeWordPoly_cut [true, false, true, false, true, false] ⟨5, by decide⟩ false
      (by decide) (by decide) (by decide)
  have h7 : snakeWordPolynomial [true, false, true, false, true, false, true] =
      narayanaRec 1 * snakeWordPolynomial [true, false, true, false, true, false] +
        narayanaG 1 * (X * snakeWordPolynomial [true, false, true, false, true]) :=
    snakeWordPoly_cut [true, false, true, false, true, false, true] ⟨6, by decide⟩ true
      (by decide) (by decide) (by decide)
  have h8 : snakeWordPolynomial [true, false, true, false, true, false, true, false] =
      narayanaRec 1 * snakeWordPolynomial [true, false, true, false, true, false, true] +
        narayanaG 1 * (X * snakeWordPolynomial [true, false, true, false, true, false]) :=
    snakeWordPoly_cut [true, false, true, false, true, false, true, false] ⟨7, by decide⟩ false
      (by decide) (by decide) (by decide)
  have h9 : snakeWordPolynomial [true, false, true, false, true, false, true, false, true] =
      narayanaRec 1 * snakeWordPolynomial [true, false, true, false, true, false, true, false] +
        narayanaG 1 * (X * snakeWordPolynomial [true, false, true, false, true, false, true]) :=
    snakeWordPoly_cut [true, false, true, false, true, false, true, false, true] ⟨8, by decide⟩ true
      (by decide) (by decide) (by decide)
  have hn2 : narayanaRec 2 = (1 + X) * narayanaRec 1 + X := by
    simpa only [narayanaG_one, mul_one] using narayanaG_relation 1
  unfold alternatingSnakeWord
  simp only [h9, h8, h7, h6, h5, h4, h3, h2, h1, snakeWordPolynomial_initial]
  rw [hn2]
  simp only [narayanaG_one, one_mul]
  norm_num [narayanaRec]
  simp only [map_ofNat]
  ring
