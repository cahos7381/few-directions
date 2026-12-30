module

public import Lift30.Background.Structure.Bands28Profile
public import Lift30.Background.Rigidity.PrismScale

/-!
# Equal-step phase sets, with the exact condition on the step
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

/-- A common rotation of k successive powers, separated through exponent 2k−1. -/
def RunForm (X : Finset ℂ) (k : ℕ) : Prop :=
  ∃ a v : ℂ, ‖a‖=1 ∧ ‖v‖=1 ∧ Distinct v (2*k) ∧ X=Rim.shift a (arc v k)

/-- A pair of opposite phases and an independently chosen third phase. -/
def SplitForm (X : Finset ℂ) : Prop :=
  ∃ a v : ℂ, ‖a‖=1 ∧ ‖v‖=1 ∧ v^4≠1 ∧ X=Rim.shift a {1,-1,v}

open Turn.Rim

theorem shift_product (a : ℂ) (S : Finset ℂ) :
    shift a S * shift a S=shift (a^2) (S*S) := by
  ext z
  rw [mem_mul,mem_shift]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_shift.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_shift.mp hy
    exact ⟨_,mul_mem_mul hp hq,by rw [pow_two,mul_mul_mul_comm]⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hw
  exact ⟨_,mem_shift.mpr ⟨p,hp,rfl⟩,_,mem_shift.mpr ⟨q,hq,rfl⟩,by rw [pow_two,mul_mul_mul_comm]⟩

theorem unit_shift (ha : ‖a‖=1) (hs : UnitSet S) : UnitSet (shift a S) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_shift.mp hz
  rw [norm_mul,ha,hs _ hu,one_mul]

theorem power_shift (ha : a≠0) : SamePower (shift a S) m ↔ SamePower S m := by
  constructor
  · intro hs x hx y hy
    have he := hs _ (mem_shift.mpr ⟨x,hx,rfl⟩) _ (mem_shift.mpr ⟨y,hy,rfl⟩)
    rw [mul_pow,mul_pow] at he
    exact mul_left_cancel₀ (pow_ne_zero _ ha) he
  intro hs x hx y hy
  obtain ⟨p,hp,rfl⟩ := mem_shift.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_shift.mp hy
  rw [mul_pow,mul_pow,hs p hp q hq]

theorem rotate (ha : ‖a‖=1) (hs : Obstruction S) : Obstruction (shift a S) := by
  have h := unit_ne ha
  refine ⟨unit_shift ha hs.unit,?_,?_,?_⟩
  · rw [shift_size h]; exact hs.depth
  · rw [shift_product,shift_size (pow_ne_zero _ h),shift_size h,hs.width]
  rw [shift_size h,power_shift h]
  exact hs.different

theorem power_arc (hk : 2≤k) : SamePower (arc v k) m ↔ v^m=1 := by
  constructor
  · intro hs
    simpa using hs _ (mem_arc.mpr ⟨1,by omega,rfl⟩) _ (mem_arc.mpr ⟨0,by omega,rfl⟩)
  intro he x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,_,rfl⟩ := mem_arc.mp hy
  rw [←pow_mul,←pow_mul,mul_comm i,mul_comm j,pow_mul,pow_mul,he,one_pow,one_pow]

theorem run_info (hs : RunForm X k) (hk : 2≤k) : X.card=k ∧ Obstruction X := by
  obtain ⟨a,v,ha,hv,hd,rfl⟩ := hs
  have hn := unit_ne hv
  have hc := hd.card hn (n:=k) (by omega)
  refine ⟨by rw [shift_size (unit_ne ha),hc], rotate ha ?_⟩
  refine ⟨?_,by omega,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_arc.mp hz
    rw [norm_pow,hv,one_pow]
  · rw [arc_products (by omega),hc,hd.card hn (by omega)]
  rw [hc,power_arc hk]
  exact hd _ (by omega) (by omega)

theorem run_of (hs : Obstruction X) (hc : X.card=k) (ha : ‖a‖=1) (hv : ‖v‖=1)
    (he : X=shift a (arc v k)) : RunForm X k := by
  have hk := hs.depth
  rw [hc] at hk
  have ht := hs.width
  have hb := hs.different
  rw [hc,he,shift_product,shift_size (pow_ne_zero _ (unit_ne ha)),arc_products (by omega)] at ht
  rw [hc,he,power_shift (unit_ne ha),power_arc hk] at hb
  refine ⟨a,v,ha,hv,?_,he⟩
  intro j hj hjk hv'
  by_cases hh : j=2*k-1
  · exact hb (hh ▸ hv')
  have hl := full_arc ht (i:=j) (j:=0) (by omega) (by omega) (hv'.trans (pow_zero _).symm)
  omega

theorem pair_arc : arc v 2 = {1,v} := by
  ext z
  rw [mem_arc,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact ⟨0, by decide,pow_zero _⟩
  exact ⟨1,by decide,pow_one _⟩

theorem three_arc : arc v 3 = {1,v,v^2} := by
  ext z
  rw [mem_arc,mem_insert,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp
  rintro (rfl|rfl|rfl)
  · exact ⟨0,by decide,pow_zero _⟩
  · exact ⟨1,by decide,pow_one _⟩
  exact ⟨2,by decide,rfl⟩

theorem two (hs : Obstruction X) (hc : X.card=2) : RunForm X 2 := by
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp hc
  have ha := hs.unit a (by rw [he];simp)
  have hb := hs.unit b (by rw [he];simp)
  apply run_of (v:=b/a) hs hc ha (by rw [norm_div,hb,ha,div_one])
  rw [pair_arc,he]
  simp [shift,mul_div_cancel₀ _ (unit_ne ha)]

theorem middle (hs : Obstruction X) (hc : X.card=3) (he : X={a,b,c}) (hp : b^2=a*c) :
    RunForm X 3 := by
  have ha := hs.unit a (by rw [he];simp)
  have hb := hs.unit b (by rw [he];simp)
  apply run_of (v:=b/a) hs hc ha (by rw [norm_div,hb,ha,div_one])
  have ht : a*(b/a)^2=c := by
    rw [div_pow,hp,pow_two]
    field_simp [unit_ne ha]
  rw [three_arc,he]
  simp [shift,mul_div_cancel₀ _ (unit_ne ha),ht]

end Bands
end Directions
