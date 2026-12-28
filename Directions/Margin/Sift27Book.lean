module

public import Directions.Margin.Sift27Frame

/-!
# One codebook for every small direction group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations

variable {n K D₀ : ℕ} {q : ℝ} {r : ℂ → ℝ} {Q : Finset Five}

def book (P T : Finset ℂ) (n : ℕ) (q : ℝ) (r : ℂ → ℝ) :=
  (T.filter (little (codes P) n q r)).biUnion (fun d => words (outerBall (codes P) q r d))

theorem book_card (h : Packing (codes P) T n q r) (ha : 2 ≤ n)
    (hm : (lines P).card ≤ 2 * P.card) :
    (book P T n q r).card ≤ (2 * n^5) * P.card := by
  have hb : (codes P).card ≤ 2 * P.card := by rw [← card_lines]; exact hm
  unfold book
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ (n^5) ?_).trans ?_
  · intro d hd
    rw [words_card]
    exact Nat.pow_le_pow_left (little_card (mem_filter.mp hd).2 ha) _
  · rw [smul_eq_mul]
    have ht := (card_filter_le T (little (codes P) n q r)).trans ((card_le_card h.sub).trans hb)
    exact (Nat.mul_le_mul_right (n^5) ht).trans_eq (by ring)

theorem in_book (hl : little (codes P) n q r d) (hd : d ∈ T) {v : Five}
    (hv : v ∈ words (outerBall (codes P) q r d)) : v ∈ book P T n q r :=
  mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,hl⟩,hv⟩

def frames (P : Finset ℂ) (Q : Finset Five) (s : ℂ → ℂ) :=
  (P ×ˢ P).filter fun e => ∃ z, Frame P e.1 (s e.1) e.2 z ∧ word e.1 (s e.1) e.2 z ∈ Q

theorem frames_few (hg : General P) (hn : viewLimit K D₀ ≤ P.card)
    (hq : Q.card ≤ D₀ * P.card) (s : ℂ → ℂ) :
    K * (frames P Q s).card < P.card^2 := by
  let Rel := fun (e : ℂ × ℂ) (w : Five) =>
    ∃ z, Frame P e.1 (s e.1) e.2 z ∧ word e.1 (s e.1) e.2 z = w
  refine sparse_view hg hn (filter_subset _ _) s ((codebook Rel ?_ ?_).trans hq)
  · intro e he
    obtain ⟨z,hf,hw⟩ := (mem_filter.mp he).2
    exact ⟨_,hw,z,hf,rfl⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ w _ ⟨z,hz,he⟩ ⟨z',hz',he'⟩
    exact frame_view hg hz' hz (he.trans he'.symm)

end Directions.BandGap.Sift
