module

public import Directions.Conic.PetalSample

/-!
# The least containing polygon order survives arbitrary deletions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem powers_constant (hu : UnitSet (P.image F)) (hp : 5≤P.card)
    (hm : 0<m) (hf : FitsOrder P m) :
    ∃ c : ℂ, ∀ z∈products (P.image F), z^m=c := by
  obtain ⟨p,hp'⟩ := (card_pos.mp (by omega : 0<P.card)).image F
  have hp₀ := unit_ne (hu _ hp')
  let L := multiplyBy p⁻¹ (inv_ne_zero hp₀)
  have he : P.image (F.trans L)=(P.image F).image L := by rw [image_image];rfl
  have h₁ : 1∈P.image (F.trans L) :=
    he.symm.subset (mem_image.mpr ⟨_,hp',inv_mul_cancel₀ hp₀⟩)
  have hh : UnitSet (P.image (F.trans L)) := by
    rw [he]
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    change ‖p⁻¹*q‖=1
    rw [norm_mul,norm_inv,hu _ hp',hu _ hq,inv_one,one_mul]
  have hw (q) (hq : q∈P.image F) : q^m=p^m := by
    have ht := (mem_roots hm).mp
      (hf.normal hm hp hh h₁ (he.symm.subset (mem_image_of_mem _ hq)))
    change (p⁻¹*q)^m=1 at ht
    rw [mul_pow,inv_pow,inv_mul_eq_one₀ (pow_ne_zero m hp₀)] at ht
    exact ht.symm
  refine ⟨p^m*p^m,?_⟩
  intro z hz
  obtain ⟨u,hu',v,hv,-,rfl⟩ := (mem_products hu).mp hz
  rw [mul_pow,hw _ hu',hw _ hv]

namespace Sample
variable (o : Sample S g h k r)
include o

theorem order_iff (he : P.image F=S) (hp : 5≤P.card) (hm : 0<m) :
    FitsOrder P m ↔ h∣m ∧ g^m=1 := by
  have hk := o.deep
  refine ⟨fun hf => ?_,fun ⟨hd,hg⟩ => ⟨F,he.subset.trans (o.inside.trans (layers_sub o.hp hm hd hg))⟩⟩
  obtain ⟨c,hc⟩ := powers_constant (F:=F) (by rw [he];exact o.unit) hp hm hf
  rw [he,o.labels] at hc
  have hr : roots h⊆layers g h (2*k-1) := layers_roots (by omega)
  have h₁ := hc _ (hr (one_mem_roots o.hp))
  rw [one_pow] at h₁
  subst c
  have hh : IsPrimitiveRoot (cexp (2*Real.pi*Complex.I/h)) h :=
    isPrimitiveRoot_exp _ o.hp.ne'
  exact ⟨hh.dvd_of_pow_eq_one _ (hc _ (hr ((mem_roots o.hp).mpr hh.pow_eq_one))),
    hc _ (layers_gen (by omega) o.hp)⟩

theorem high (he : P.image F=S) (hp : 5≤P.card) (hm : 0<m) (hf : FitsOrder P m) :
    h∣m ∧ 2*k*h≤m := by
  obtain ⟨hd,hg⟩ := (o.order_iff he hp hm).mp hf
  refine ⟨hd,?_⟩
  obtain ⟨j,rfl⟩ := hd
  rw [mul_comm h j]
  refine Nat.mul_le_mul_right _ (le_of_not_gt ?_)
  intro hj
  exact o.order j (Nat.pos_of_mul_pos_left hm) hj (by rw [←pow_mul,hg])

end Sample

end Turn.Petals

end Directions
