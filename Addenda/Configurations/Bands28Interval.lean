module

public import Addenda.Configurations.Bands28Indices

/-!
# An inverse theorem for products contained in a geometric interval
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

open Turn.Rim

variable {L : ℕ} {A : Finset ℕ}

/-- A base phase x identifies the products xX with a set of exponents. -/
structure Chart (X : Finset ℂ) (a v x : ℂ) (A : Finset ℕ) (L r : ℕ) : Prop where
  anchor : x∈X
  normal : UnitSet X
  scale : a≠0
  step : v≠0
  square : x*x=a*v^r
  inside : X*X⊆shift a (arc v L)
  base : r∈A
  short : ∀ i∈A, i<L
  exact_size : A.card=X.card
  image : ∀ i∈A, ∃ p∈X, x*p=a*v^i

theorem chart (hu : UnitSet X) (hx : x∈X) (ha : a≠0) (hv : v≠0)
    (hs : X*X⊆shift a (arc v L)) : ∃ A r, Chart X a v x A L r := by
  have hd (p : ℂ) : ∃ i : ℕ, p∈X → i<L ∧ x*p=a*v^i := by
    by_cases hp : p∈X
    · obtain ⟨w,hw,he⟩ := mem_shift.mp (hs (mul_mem_mul hx hp))
      obtain ⟨i,hi,rfl⟩ := mem_arc.mp hw
      exact ⟨i,fun _ => ⟨hi,he.symm⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose idx hi using hd
  refine ⟨X.image idx,idx x,hx,hu,ha,hv,(hi x hx).2,hs,mem_image_of_mem _ hx,?_,?_,?_⟩
  · intro i h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (hi p hp).1
  · apply card_image_of_injOn
    intro p hp q hq h
    exact mul_left_cancel₀ (unit_ne (hu _ hx))
      ((hi p hp).2.trans (by rw [h,←(hi q hq).2]))
  intro i h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact ⟨p,hp,(hi p hp).2⟩

namespace Chart
variable (f : Chart X a v x A L r)
include f

theorem sums {i j : ℕ} (hi : i∈A) (hj : j∈A) :
    ∃ l<L, v^(i+j)=v^(r+l) := by
  obtain ⟨p,hp,he⟩ := f.image _ hi
  obtain ⟨q,hq,hw⟩ := f.image _ hj
  obtain ⟨u,hu,ht⟩ := mem_shift.mp (f.inside (mul_mem_mul hp hq))
  obtain ⟨l,hl,rfl⟩ := mem_arc.mp hu
  refine ⟨l,hl,mul_left_cancel₀ (mul_ne_zero f.scale f.scale) ?_⟩
  rw [pow_add,pow_add,mul_mul_mul_comm a a,←he,←hw,mul_mul_mul_comm x p,
    f.square,←ht,mul_mul_mul_comm a (v^r)]

theorem gap (hd : Distinct v (L+1)) : Gap A L r := by
  refine ⟨f.base,f.short,?_⟩
  intro i hi j hj
  obtain ⟨l,hl,he⟩ := f.sums hi hj
  constructor
  · intro h
    apply hd (1+l) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero (i+j) f.step)
    rw [←pow_add,←Nat.add_assoc,h,←he,mul_one]
  intro h
  rw [h,pow_add,pow_add] at he
  have := hd.inj f.step (i:=L) (j:=l) (by omega) (by omega)
    (mul_left_cancel₀ (pow_ne_zero _ f.step) he)
  omega

theorem wider (hd : Distinct v (L+2)) : Wider A L r := by
  intro i hi j hj
  obtain ⟨l,hl,he⟩ := f.sums hi hj
  constructor
  · intro h
    apply hd (2+l) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero (i+j) f.step)
    rw [←pow_add,←Nat.add_assoc,h,←he,mul_one]
  intro h
  rw [h,Nat.add_assoc,pow_add v r (L+1),pow_add v r l] at he
  have := hd.inj f.step (i:=L+1) (j:=l) (by omega) (by omega)
    (mul_left_cancel₀ (pow_ne_zero _ f.step) he)
  omega

theorem fill (hd : Distinct v (L+2)) (hc : L+1≤2*X.card) :
    ∃ b, ‖b‖=1 ∧ X=shift b (arc v X.card) := by
  have g := f.gap (fun i hi hj => hd i hi (by omega))
  obtain ⟨j,hj,he⟩ := g.consecutive (by rwa [f.exact_size]) (f.wider hd)
  obtain ⟨b,hb,ht⟩ := f.image _ hj
  have hn := f.normal b hb
  refine ⟨b,hn,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_shift.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hu
    obtain ⟨p,hp,hx⟩ := f.image (j+i) (by rw [he,mem_Ico,f.exact_size];omega)
    have hp' : b*v^i=p := mul_left_cancel₀ (unit_ne (f.normal x f.anchor))
      (by rw [←mul_assoc,ht,hx,pow_add,mul_assoc])
    rwa [hp']
  rw [shift_size (unit_ne hn),hd.card f.step]
  · have := g.limit
    rw [f.exact_size] at this
    omega

end Chart

/-- At most k phases can have all products in a proper interval of 2k−1
steps. Except at order 2k, equality forces successive powers with that step. -/
theorem interval (hu : UnitSet X) (ha : a≠0) (hv : v≠0)
    (hd : Distinct v (2*k)) (hs : X*X⊆shift a (arc v (2*k-1))) (hk : 0<k) :
    X.card≤k ∧ (k≤X.card → v^(2*k)≠1 → ∃ b, ‖b‖=1 ∧ X=shift b (arc v k)) := by
  rcases X.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty]
    exact ⟨by omega,fun hc => by omega⟩
  obtain ⟨A,r,f⟩ := chart hu hx ha hv hs
  have hl := (f.gap (by rwa [show 2*k-1+1=2*k by omega])).limit
  rw [f.exact_size] at hl
  refine ⟨by omega,fun hc hn => ?_⟩
  have ht : Distinct v (2*k-1+2) := by
    intro i hi hj
    by_cases he : i=2*k
    · rwa [he]
    exact hd i hi (by omega)
  rw [←show X.card=k by omega]
  exact f.fill ht (by omega)

end Bands
end Directions
