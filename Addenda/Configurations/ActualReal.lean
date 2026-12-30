module

public import Addenda.Configurations.ActualPinned

/-!
# A finite algebraic catalog of all real affine classes below the threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Actual

open scoped Classical
open Scale Transfer Gauge Atlas
variable {ι : Type} [Fintype ι] {f : ι → ℂ} {P Q : Finset ℂ} {a b c : ℂ} {n m : ℕ}

def policy (P : Finset ℂ) := General P ∧ 2*(lines P).card + 2 < Tight.width P.card

def forms (n : ℕ) :=
  {C : Set (Finset ℂ) | ∃ P, P.card=n ∧ policy P ∧ affineClass P=C}

def normal (a b c : ℂ) (h : turn a b c≠0) : PlaneMap :=
  (frame a b c h).trans (multiplyBy (((turn a b c):ℂ)⁻¹) (inv_ne_zero (ofReal_ne_zero.mpr h)))

theorem normal_re (h : turn a b c≠0) (z : ℂ) :
    (normal a b c h z).re=det (z-a) (c-a)/turn a b c := by
  rw [normal,AffineEquiv.trans_apply,multiplyBy_apply,← ofReal_inv]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,frame_re]
  rw [div_eq_inv_mul]

theorem normal_im (h : turn a b c≠0) (z : ℂ) :
    (normal a b c h z).im=det (b-a) (z-a)/turn a b c := by
  rw [normal,AffineEquiv.trans_apply,multiplyBy_apply,← ofReal_inv]
  simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,frame_im]
  rw [div_eq_inv_mul]

theorem normal_pins (h : turn a b c≠0) :
    normal a b c h a=0 ∧ normal a b c h b=1 ∧ normal a b c h c=I := by
  have hb : det (b-a) (c-a)/turn a b c=1 := div_self h
  have hn (v : ℂ) : det v v=0 := by unfold det;ring
  refine ⟨?_,?_,?_⟩
  · simp [normal,frame_origin]
  · exact Complex.ext ((normal_re h b).trans hb)
      (by rw [normal_im,hn,zero_div,one_im])
  exact Complex.ext (by rw [normal_re,hn,zero_div,I_re]) ((normal_im h c).trans hb)

theorem policy.fixed_of (hp : policy P) (F : PlaneMap)
    (ha : a∈P) (hb : b∈P) (hc : c∈P) (h₀ : F a=0) (h₁ : F b=1) (hI : F c=I) :
    P.image F∈fixed P.card :=
  ⟨card_image_of_injective P F.injective,hp.1.image_affine F,
    by rw [card_lines_affine];exact hp.2,
    mem_image.mpr ⟨a,ha,h₀⟩,mem_image.mpr ⟨b,hb,h₁⟩,mem_image.mpr ⟨c,hc,hI⟩⟩

theorem policy.choose (hp : policy P) (hn : 2<P.card) :
    ∃ F : PlaneMap, P.image F∈fixed P.card := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  have h := hp.1.turn_ne hx hy hz hxy hxz hyz
  obtain ⟨h₀,h₁,hI⟩ := normal_pins h
  exact ⟨_,hp.fixed_of _ hx hy hz h₀ h₁ hI⟩

theorem forms_eq (hn : 2<n) : forms n=affineClass '' fixed n := by
  ext C
  constructor
  · rintro ⟨P,rfl,hp,rfl⟩
    obtain ⟨F,hF⟩ := hp.choose hn
    exact ⟨_,hF,affineClass_image F P⟩
  rintro ⟨P,hP,rfl⟩
  obtain ⟨rfl,hg,hm,_⟩ := hP
  exact ⟨P,rfl,⟨hg,hm⟩,rfl⟩

theorem forms_finite (hn : 2<n) : (forms n).Finite := by
  rw [forms_eq hn]
  exact (fixed_finite n).image _

end Actual

end Directions
