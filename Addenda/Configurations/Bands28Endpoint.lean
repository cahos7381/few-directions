module

public import Addenda.Configurations.Bands28Mirror

/-!
# Exact use of a palette with one missing class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

/-- No extra rotational symmetry of a set of chosen phases. -/
def RigidChoice (Y : Finset ℂ) := ∀ c : ℂ, (∀ y∈Y, c*y∈Y) → c=1

theorem Choice.complete (s : Choice Y k d) :
    Y*Y=(roots (2*k)).erase d ↔ RigidChoice Y := by
  have hd := unit_ne (roots_unit s.pos s.omitted)
  constructor
  · intro he c hc
    obtain ⟨y,hy⟩ := card_pos.mp (s.positive.trans_eq s.size.symm)
    have ht : c∈roots (2*k) := by
      have ht := mul_mem_roots s.pos (s.sub (hc y hy)) (inv_mem_roots s.pos (s.sub hy))
      rwa [mul_assoc,mul_inv_cancel₀ (unit_ne (s.unit _ hy)),mul_one] at ht
    have ha := mul_mem_roots s.pos ht s.omitted
    have hn := (s.missing ha).mpr (by rwa [mul_div_cancel_right₀ _ hd])
    rw [he,mem_erase] at hn
    exact mul_right_cancel₀ hd (by rw [one_mul]; by_contra h;exact hn ⟨h,ha⟩)
  intro hs
  ext z
  rw [mem_erase]
  constructor
  · intro hz
    refine ⟨fun h => s.avoids (h ▸ hz),?_⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hz
    exact mul_mem_roots s.pos (s.sub hp) (s.sub hq)
  rintro ⟨hn,hz⟩
  by_contra h
  exact hn ((div_eq_one_iff_eq hd).mp (hs _ ((s.missing hz).mp h)))

theorem shift_cancel (ha : a≠0) :
    shift a X=shift a Y ↔ X=Y := by
  refine ⟨fun he => ?_,fun h => by rw [h]⟩
  have := congrArg (shift a⁻¹) he
  rwa [shift_comp,shift_comp,inv_mul_cancel₀ ha,shift_one,shift_one] at this

theorem palette_injective (hh : 0<h) (hu : UnitSet X) (hw : UnitSet Y) :
    Palette h X=Palette h Y ↔ X=Y := by
  refine ⟨fun he => ?_,fun h => by rw [h]⟩
  have ht := congrArg (Finset.image (fun z : ℂ => z^h)) he
  rw [palette_power hh hu,palette_power hh hw] at ht
  exact (shift_cancel (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).mp ht

theorem end_used (s : Reading P h k F X) (hv : ‖v‖=1)
    (hd : Distinct v (2*k)) (hp : v^(2*k)=1)
    (hb : ‖b‖=1) (he : X=shift b Y) (hc : Choice Y k (v^(2*k-1))) :
    codes P=Palette h (shift (b^2) (arc v (2*k-1))) ↔ RigidChoice Y := by
  have hn := pow_ne_zero 2 (unit_ne hb)
  rw [s.actual,palette_injective s.sample.pos (s.sample.unit.prod s.sample.unit)
    (unit_shift (by rw [norm_pow,hb,one_pow]) (arc_norm hv _)),he,shift_product,
    shift_cancel hn,end_arc hc.positive hd hp,hc.complete]

/-- The support may be a proper subset of the palette. The equality test
uses only the k choices of one representative from each reflected pair. -/
theorem endpoint (hg : General P) (hh : 0<h) (hk : 2≤k)
    (ha : ‖a‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k)) (hp : v^(2*k)=1)
    (hs : codes P⊆Palette h (shift a (arc v (2*k-1))))
    (hn : large P.card (2*k-1)) (hw : (2*k-1)*h+7≤2*P.card) :
    P.card≤k*h+1 ∧ ∃ (F : PlaneMap) (b : ℂ) (Y : Finset ℂ),
      ‖b‖=1 ∧ b^2=a ∧ Choice Y k (v^(2*k-1)) ∧ Reading P h k F (shift b Y) ∧
      (codes P=Palette h (shift a (arc v (2*k-1))) ↔ RigidChoice Y) := by
  obtain ⟨F,X,s,hx⟩ := read hg hh hk ha hv hd hs hn hw
  obtain ⟨b,Y,hb,he,ht,hu⟩ := end_choice s.sample.unit s.size (by omega) ha hv hd hx hp
  exact ⟨s.card,F,b,Y,hb,he,hu,ht ▸ s,by rw [←he];exact end_used s hv hd hp hb ht hu⟩

theorem end_allowed (s : Packed S (shift b Y) h)
    (hd : Distinct v (2*k)) (hp : v^(2*k)=1)
    (hb : ‖b‖=1) (hc : Choice Y k (v^(2*k-1))) :
    codes S ⊆ Palette h (shift (b^2) (arc v (2*k-1))) ∧
    (codes S=Palette h (shift (b^2) (arc v (2*k-1))) ↔ RigidChoice Y) := by
  have hv := roots_unit hc.pos ((mem_roots hc.pos).mpr hp)
  have hn := pow_ne_zero 2 (unit_ne hb)
  rw [show codes S=Palette h (shift b Y*shift b Y) from s.codes_eq,shift_product]
  rw [palette_injective s.pos (unit_shift (by rw [norm_pow,hb,one_pow]) (hc.unit.prod hc.unit))
    (unit_shift (by rw [norm_pow,hb,one_pow]) (arc_norm hv _)),shift_cancel hn,
    end_arc hc.positive hd hp,hc.complete]
  refine ⟨palette_mono _ (image_mono _ ?_),Iff.rfl⟩
  intro z hz
  refine mem_erase.mpr ⟨fun he => hc.avoids (he ▸ hz),?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  exact mul_mem_roots hc.pos (hc.sub hx) (hc.sub hy)

end Bands
end Directions
