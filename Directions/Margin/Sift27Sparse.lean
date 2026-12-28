module

public import Directions.Margin.Sift27Cases

/-!
# A simultaneous density bound on all repeated-label exceptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}
variable {w u v : ℂ} {Q : Finset Five}
open Wiring.Sectors

theorem Scene.crossing (H : Scene P A T a q R B s r t Y d x y)
    (hw : w = y ∨ w = s y) (he : fan (s x) w ∉ absent P q t R d x) :
    (x,y) ∈ frames P (book P T a q t) s ∪ nearby P (book P T a q t) s a := by
  have hn : fan (s x) w ∈ (neighbors P t R d x).image (fan x) := by
    by_contra h
    exact he (mem_sdiff.mpr ⟨(H.move_w hw).2,h⟩)
  obtain ⟨z,hz,hc⟩ := mem_image.mp hn
  rcases le_or_gt ‖z-w‖ (t d) with h|h
  · exact mem_union_right _ (H.close_case hw hz hc h)
  · exact mem_union_left _ (H.far_case hw hz hc h)

theorem failures_subset (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) :
    failures P A T a q R s r t ⊆
      frames P (book P T a q t) s ∪ nearby P (book P T a q t) s a := by
  rintro ⟨x,y⟩ he
  obtain ⟨hxy,d,hd,hl,hlink,hbad⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have H : Scene P A T a q R B s r t Y d x y := ⟨g,h,hr,hd,hl,hx,hy,hlink⟩
  by_cases hb : fan (s x) y ∈ absent P q t R d x
  · exact H.crossing (Or.inr rfl) (fun h => hbad ⟨hb,h⟩)
  · exact H.crossing (Or.inl rfl) hb

def density (a : ℕ) := a * (1+a^2)

def sparseLimit (a : ℕ) :=
  max (viewLimit (density a) (2*a^5)) (pairLimit (density a) (2*a^5))

theorem few_failures (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) (hp : 0 < P.card) (hm : (lines P).card ≤ 2 * P.card)
    (hchief : ¬ Chief P 2) (hn : sparseLimit a ≤ P.card) :
    a * (failures P A T a q R s r t).card < P.card^2 := by
  have hc := book_card h g.two hm
  have h₁ := frames_few g.general (max_le_iff.mp hn).1 hc s
  have h₂ := nearby_card g.general hp hm hchief (max_le_iff.mp hn).2 hc s a
  have hu := (card_le_card (failures_subset g h hr)).trans (card_union_le ..)
  apply Nat.lt_of_mul_lt_mul_left _ (a:=1+a^2)
  unfold density at h₁ h₂
  linarith only [h₁,h₂,Nat.mul_le_mul_left (a*(1+a^2)) hu]

end Directions.BandGap.Sift
