module

public import Addenda.Configurations.Bands28Champion

/-!
# Only the one-hole support permits a centre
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

theorem rigid_shift (ha : a≠0) (hr : RigidChoice T) : RigidChoice (shift a T) := by
  intro c h
  apply hr
  intro z hz
  obtain ⟨y,hy,he⟩ := mem_shift.mp (h _ (mem_shift.mpr ⟨_,hz,rfl⟩))
  rw [mul_left_comm c] at he
  exact mul_left_cancel₀ ha he ▸ hy

theorem central_pattern (s : Solution X T) (hr : RigidChoice T)
    (hf : AntipodeFree X) (hc : Covered X) (hi : 1∈X) :
    Phase.Pattern X X.card := by
  obtain ⟨A,rfl⟩ := exists_lift s.unit
  have he : coords A*coords A=coords (A*A) :=
    (image_mul (Units.coeHom ℂ) (s:=A) (t:=A)).symm
  have hv : coords (A*A)=T := he.symm.trans s.labels
  have hall : Signed.signed (-1 : ℂˣ) A=A*A := by
    rw [Signed.signed,union_eq_left]
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_translate_iff.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [←mem_coords,←he,neg_one_mul]
    simpa only [Units.val_neg,Units.val_mul,pow_two] using hc _ (mem_coords.mpr hu)
  have ha : Signed.Small (-1 : ℂˣ) A := by
    refine ⟨Phase.sign,from_free hf,mem_coords.mp hi,?_⟩
    have h := s.width
    rw [←hv,card_coords,card_coords] at h
    rw [hall]
    omega
  obtain ⟨H,hH⟩ := ha.hyper
  have q := Phase.quotient hH.group
  have ht := hH.saturated ha q
  have ho : H.card=1 := by
    have hs : H⊆{1} := by
      intro u hu
      refine mem_singleton.mpr (Units.ext ?_)
      rw [Units.val_one]
      apply hr
      rw [←hv]
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      rw [mul_comm (u:ℂ)]
      exact mem_coords.mpr (ht.subset (mul_mem_mul hv hu))
    exact le_antisymm (by simpa only [card_singleton] using card_le_card hs)
      (card_pos.mpr hH.group.nonempty)
  have ht' := from_transversal (hH.reduced ha q)
  have eq : A.image (powMonoidHom H.card : ℂˣ →* ℂˣ)=A := by
    rw [ho]
    simp [powMonoidHom]
  rw [eq] at ht'
  rw [card_coords]
  exact ht'

theorem Solution.central (s : Solution X T) (hr : RigidChoice T) (hc : CentralTest X h) :
    Even X.card ∧ Odd h ∧ Punctured T X.card := by
  obtain ⟨ho,hf,hw⟩ := hc
  have hs := s.width
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by omega)
  have hn := unit_ne (s.unit _ hx)
  have hi : ‖x⁻¹‖=1 := by rw [norm_inv,s.unit _ hx,inv_one]
  have hg := central_pattern (s.scale hi) (rigid_shift (pow_ne_zero _ (inv_ne_zero hn)) hr)
    (scale_free hf (inv_ne_zero hn)) (scale_covered hw _)
    (mem_shift.mpr ⟨_,hx,inv_mul_cancel₀ hn⟩)
  rw [shift_size (inv_ne_zero hn)] at hg
  refine ⟨hg.even,ho,to_hole (by omega) hs.symm
    (by rw [←s.labels];exact s.unit.prod s.unit) ?_⟩
  have hp : 0<2*X.card := by omega
  have hsub : shift (x⁻¹^2) T⊆roots (2*X.card) := by
    rw [←(s.scale hi).labels]
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    exact mul_mem_roots hp (hg.sub hu) (hg.sub hv)
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_div.mp hz
  have he := div_root hp (hsub (mem_shift.mpr ⟨u,hu,rfl⟩))
    (hsub (mem_shift.mpr ⟨v,hv,rfl⟩))
  rwa [mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn))] at he

end Bands
end Directions
