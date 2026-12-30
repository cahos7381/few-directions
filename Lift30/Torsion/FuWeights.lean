/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMultiplicity

/-!
# The weighted diagonal sectors of the sign partition
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p a b x y s t : ℂ} {m : ℕ} {U V : Finset ℂ}

/-- An endpoint is counted once for an ordinary line and twice
if the tangent at that endpoint goes through the pole. -/
def weight (p : ℂ) (U : Finset ℂ) := U.card + (U.filter fun x => partner p x = x).card

theorem weight_even (hi : ∀ x ∈ U, partner p x ∈ U ∧ partner p (partner p x) = x) :
    Even (weight p U) := by
  let w : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re,z.im)
  have hwinj : Function.Injective w := by
    intro z t h
    have he : (z.re,z.im) = (t.re,t.im) := congrArg ofLex h
    exact Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  let L := U.filter fun x => w x ≤ w (partner p x)
  let R := U.filter fun x => w (partner p x) ≤ w x
  have hu : L ∪ R = U := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    have := le_total (w x) (w (partner p x))
    tauto
  have hv : L ∩ R = U.filter fun x => partner p x = x := by
    ext x
    simp only [L,R,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1.1,hwinj (le_antisymm h.2.2 h.1.2)⟩,
      fun h => ⟨⟨h.1,by rw [h.2]⟩,⟨h.1,by rw [h.2]⟩⟩⟩
  have hc : L.card = R.card := by
    apply card_bij (fun x _ => partner p x)
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(hi x hx).1,by rwa [(hi x hx).2]⟩
    · intro x hx y hy h
      exact (hi x (mem_filter.mp hx).1).2.symm.trans
        ((congrArg (partner p) h).trans (hi y (mem_filter.mp hy).1).2)
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact ⟨_,mem_filter.mpr ⟨(hi x hx).1,by rwa [(hi x hx).2]⟩,(hi x hx).2⟩
  have h := card_union_add_card_inter L R
  rw [hu,hv,hc] at h
  exact ⟨R.card,h⟩

def diagonal (m : ℕ) (p s : ℂ) := weight p (sector m p s s)

theorem diagonal_even (hm : 0 < m) (ho : ‖p‖ ≠ 1) (s : ℂ) :
    Even (diagonal m p s) := by
  apply weight_even
  intro x hx
  obtain ⟨h,he,he'⟩ := mem_cell.mp hx
  obtain ⟨hy,hh⟩ := swap_hit (by omega) ho h
  exact ⟨mem_cell.mpr ⟨hy,he',by rw [hh];exact he⟩,hh⟩

theorem weighted_cut (d : Plane m p a b) :
    weight p (hits (2*m) p) = diagonal m p 1 + diagonal m p (-1) +
      (sector m p 1 (-1)).card + (sector m p (-1) 1).card := by
  have hm : 0 < m := by obtain ⟨k,hk⟩ := d.odd;omega
  have hc := cut hm d.hy
  have h₁ := d.split 1
  have h₂ := d.split (-1)
  let U := (hits (2*m) p).filter fun x => partner p x = x
  have hu := cut (T:=U) (y:=id) hm (fun x hx => d.hx _ (mem_filter.mp hx).1)
  have he (s : ℂ) : halfClass U id m s =
      (sector m p s s).filter fun x => partner p x = x := by
    ext x
    simp only [U,sector,halfClass,mem_filter,mem_cell,id_eq]
    by_cases hh : partner p x = x
    · simp [hh]
    simp [hh]
  rw [he,he] at hu
  unfold U at hu
  unfold diagonal weight sector at *
  omega

theorem diagonal_product (d : Plane m p a b) (hs : Sign s) :
    diagonal m p s ≤ 4 ∧ (diagonal m p s = 4 →
      head (ray p (conj p)) (ray a b) s s ≠ 0 ∧
      ∃ z : ℂ, z^m = 1 ∧ foot (ray p (conj p)) (ray a b) s =
        head (ray p (conj p)) (ray a b) s s * z) := by
  let U := sector m p s s
  let V := U.filter fun x => partner p x = x
  let F := ray p (conj p)
  let G := ray a b
  have hv : V ⊆ U := filter_subset ..
  have hf (x) (hx : x ∈ U) : F.Holds x (partner p x) := d.holds x (mem_cell.mp hx).1
  have hg (x) (hx : x ∈ U) : (G.scale s s).Holds (x^2) ((partner p x)^2) := d.transformed hx
  obtain ⟨h₁,h₂⟩ := weighted_product (quartic F (G.scale s s))
    (quartic_nonzero d.proper d.mixed (scale_proper d.moved hs.ne hs.ne))
    (quartic_degree ..) hv (fun x hx => quartic_root (hf x hx) (hg x hx)) (by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have h := hf x hx
      have h' := hg x hx
      rw [he] at h h'
      exact quartic_fixed h h')
  refine ⟨h₁,?_⟩
  intro hc
  obtain ⟨hn,hh⟩ := h₂ hc
  rw [quartic_head] at hn hh
  rw [quartic_foot] at hh
  refine ⟨hn,_,?_,hh⟩
  have hk : U.card + V.card = 4 := hc
  have hp (T : Finset ℂ) (ht : T ⊆ U) : (∏ x ∈ T, x)^m = s^T.card := by
    rw [← prod_pow,prod_congr rfl (fun x hx => (show x^m = s from (mem_cell.mp (ht hx)).2.1)),
      prod_const]
  rw [mul_pow,hp U (Subset.refl _),hp V hv,← pow_add,hk]
  rcases hs with rfl | rfl <;> norm_num

end Directions.BandGap.Lift.Fu
