module

public import Directions.Conic.JetAdmission

/-!
# All or few clean incidences from an external point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem fill (hp : Regular P) (hq : ∀ y∈P,q.re≠y.re)
    (hh : 2*deficit P < (hits P q).card) : ∀ x∈P,accepts P q x := by
  obtain ⟨B,hb,he⟩ := envelope hp (natDegree_X (R:=ℝ)).le (track_deg q)
  have hi : Set.InjOn (slope q) ↑(hits P q) := by
    intro x hx y hy he
    exact hits_inj P q hx hy
      (by change code (x-q)=code (y-q)
          rw [←code_on (hq x (mem_hits.mp hx).1),←code_on (hq y (mem_hits.mp hy).1),he])
  have hv (x : ℂ) (hx : x∈P) :
      B.eval (slope q x)=0 ↔ accepts P q x := by
    have h := he x hx (slope q x) (by
      rw [eval_X]
      exact ((collision (hq x hx)).mpr rfl).symm)
    rw [h,eval_X,sq_eq_zero_iff,weight_root hp hx,acceptance hp hx hq]
  have hd : B.natDegree<((hits P q).image (slope q)).card := by
    rw [card_image_of_injOn hi]
    exact hb.trans_lt hh
  have hz : B=0 := by
    apply zero_test hd
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (hv x (mem_hits.mp hx).1).mpr (mem_hits.mp hx).2
  exact fun x hx => (hv _ hx).mp (by rw [hz,eval_zero])

theorem affine_accept (L : PlaneMap) (hq : q∉P) (hx : x∈P) :
    accepts (P.image L) (L q) (L x) ↔ accepts P q x := by
  have hn (z : ℂ) (hz : z∈P) : z≠q := ne_of_mem_of_not_mem hz hq
  simp only [accepts,mem_codes,mem_image,forall_exists_index,and_imp]
  constructor
  · rintro ⟨⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,hne,he⟩,hi⟩
    have hab := ne_of_apply_ne L hne
    refine ⟨⟨a,ha,b,hb,hab,(code_affine_iff L hab (hn x hx)).mp he⟩,?_⟩
    intro y hy hyx
    exact L.injective (hi _ y hy rfl ((code_affine_iff L (hn y hy) (hn x hx)).mpr hyx))
  rintro ⟨⟨a,ha,b,hb,hab,he⟩,hi⟩
  refine ⟨⟨L a,⟨a,ha,rfl⟩,L b,⟨b,hb,rfl⟩,L.injective.ne hab,
    (code_affine_iff L hab (hn x hx)).mpr he⟩,?_⟩
  rintro _ y hy rfl he
  exact congrArg L (hi y hy ((code_affine_iff L (hn y hy) (hn x hx)).mp he))

end Jet

end Directions
