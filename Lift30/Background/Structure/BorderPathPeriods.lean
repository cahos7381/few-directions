module

public import Lift30.Background.Structure.BorderPathOverlap

/-!
# Short rotations and paired powers of the two start points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
theorem Ribbon.no_round (o : Ribbon A g c p q) (hs : Split g c p q) :
    Distinct g (2*p-2) := by
  have hl := o.len
  have hq := o.short
  have hm : ∀ z∈tile g c (p+q-1), z∉innerRun g 1 p :=
    fun _ hz hh => disjoint_left.mp hs hz (mem_union_left _ hh)
  intro k hk ht he
  apply o.barrier _ o.budget.left
    ⟨_,mem_first.mpr ⟨1,by omega,by omega,rfl⟩⟩
    (hm _ (mem_tile.mpr ⟨q-1,by omega,rfl⟩)) (hm _ (mem_tile.mpr ⟨q,by omega,rfl⟩))
  intro z hz
  obtain ⟨i,hi,hu,rfl⟩ := mem_first.mp hz
  by_cases hb : i+1≤2*p-3
  · exact mem_first.mpr ⟨i+1,by omega,hb,pow_succ' _ _⟩
  refine mem_first.mpr ⟨i+1-k,by omega,by omega,?_⟩
  rw [←pow_succ']
  calc
    _ = g^(i+1-k)*g^k := by rw [he,mul_one]
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]

theorem Ribbon.no_square_period (o : Ribbon A g c p q)
    (hi : 0 < i) (hl : i≤p+q-1) (he : g^i=1)
    (hj : g^j=c^2*g^k) : False := by
  have hv : (c^2)^i=1 := by
    have ht := congrArg (fun z : ℂ => z^i) hj
    simp only [mul_pow,←pow_mul] at ht
    rw [mul_comm j,pow_mul,he,one_pow,mul_comm k,pow_mul g i k,he,one_pow,mul_one] at ht
    rw [←pow_mul];exact ht.symm
  have hc : c∈roots (2*i) := by rw [mem_roots (by omega),pow_mul,hv]
  apply o.order (2*i) (by omega) (by omega)
  refine ⟨AffineEquiv.refl ℝ ℂ,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [o.runs] at hu
  rcases mem_twinSet.mp hu with ⟨l,-,rfl⟩|⟨l,-,rfl⟩
  · exact enlarged hi (power_root hi he _)
  exact mul_mem_roots (by omega) hc (enlarged hi (power_root hi he _))

theorem right_angle (hz : ‖z‖=1) : z.re=0 ↔ z^2= -1 := by
  have h := unit_conj hz
  have he : z*(z+conj z)=z^2+1 := by rw [mul_add,h,sq]
  rw [add_conj] at he
  constructor
  · intro hh
    rw [hh,mul_zero,ofReal_zero,mul_zero] at he
    exact eq_neg_of_add_eq_zero_left he.symm
  intro hh
  rw [hh,neg_add_cancel] at he
  have hv := (mul_eq_zero.mp he).resolve_left (unit_ne hz)
  simpa using hv

theorem reflected_bound (hu : UnitSet A) (hs : s∈A) (ht : t∈A)
    (ha : Near A s t) (hz : z∈A) (hy : y∈A) (he : z≠s) (hm : z*y=s^2) :
    (z/s).re≤(t/s).re := by
  apply ha.bound_real hu hs ht hz he hy
  have hl : ‖z/s‖=1 := by rw [norm_div,hu _ hz,hu _ hs,div_one]
  apply mul_left_cancel₀ (unit_ne hl)
  rw [unit_conj hl,div_mul_div_comm,hm,sq,div_self (mul_ne_zero (unit_ne (hu _ hs)) (unit_ne (hu _ hs)))]

theorem Ribbon.quarter (o : Ribbon A g c 3 3) (he : g^4=1) : False := by
  have hn := o.no_round o.split
  have hg : g^2= -1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_eq_one_iff] at he
    exact he.resolve_left (hn 2 (by decide) (by decide))
  have hg' : g^3= -g := by rw [show (3:ℕ)=2+1 by decide,pow_succ,hg,neg_one_mul]
  let s := c*g^2
  let t := c*g^3
  have hs : s∈tile g c (3+3-1) := mem_tile.mpr ⟨2,by decide,rfl⟩
  have ht : t∈tile g c (3+3-1) := mem_tile.mpr ⟨3,by decide,rfl⟩
  have hb (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : i+j=4) :
      (g^i/s).re≤(t/s).re := by
    have hv : g^i∈innerRun g 1 3 := mem_first.mpr ⟨_,hi,by omega,rfl⟩
    have hu : c^2*g^j∈innerRun g c 3 := mem_innerRun.mpr ⟨_,hj,by omega,rfl⟩
    apply reflected_bound (prod_unit o.unit) (o.budget.middle hs) (o.budget.middle ht)
      o.near (o.budget.left hv) (o.budget.right hu)
    · exact fun hh => disjoint_left.mp o.split hs (mem_union_left _ (hh ▸ hv))
    rw [mul_left_comm,←pow_add,hm,show s=c*g^2 by rfl,mul_pow,←pow_mul]
  have h₁ := hb 1 3 (by decide) (by decide) rfl
  have h₂ := hb 3 1 (by decide) (by decide) rfl
  have ht' : t/s=g := by
    have hv := o.cnz
    have hx := o.nz
    dsimp [s,t]
    field_simp
  have hz : ‖s‖=1 := prod_unit o.unit _ (o.budget.middle hs)
  have hr := (right_angle o.gen).mpr hg
  rw [pow_one,ht',hr] at h₁
  rw [hg',neg_div,neg_re,ht',hr] at h₂
  have hl := (right_angle (show ‖g/s‖=1 by rw [norm_div,o.gen,hz,div_one])).mp (by linarith)
  rw [div_pow,div_eq_iff (pow_ne_zero _ (unit_ne hz)),hg] at hl
  have hh : c^2=1 := by
    dsimp [s] at hl
    rw [hg,mul_pow,neg_sq,one_pow,mul_one,neg_one_mul,neg_inj] at hl
    exact hl.symm
  exact o.no_square_period (i:=4) (j:=0) (k:=0) (by decide) (by decide) he (by rw [hh,one_mul])

end Turn.Margin

end Directions
