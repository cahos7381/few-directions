/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipShape
/-!
# Finite templates on a cyclic quotient
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


/-- Test on a subset of the d-th roots of unity, independent of the large parameter r. -/
structure Template (d : ℕ) (A : Finset ℂ) : Prop where
  pos : 0<d
  sub : A⊆roots d
  balance : (A*A).card+1=2*A.card
  free : ∀ c : ℂ, c≠0 → (∀ z∈A*A, c*z∈A*A) → c=1

def stamp (a : ℂ) (A : Finset ℂ) := A.image (·*a)

def expand (a : ℂ) (r : ℕ) (A : Finset ℂ) := Phase.lift r (stamp (a^r) A)

theorem stamp_mem (ha : a≠0) : x*a∈stamp a A ↔ x∈A := by
  simp only [stamp,mem_image,mul_left_injective₀ ha |>.eq_iff,exists_eq_right]

theorem stamp_card (ha : a≠0) (A : Finset ℂ) : (stamp a A).card=A.card :=
  card_image_of_injective _ (mul_left_injective₀ ha)

theorem stamp_unit (ha : ‖a‖=1) (hu : UnitSet A) : UnitSet (stamp a A) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [norm_mul,hu _ hx,ha,one_mul]

theorem stamp_square (a : ℂ) (A : Finset ℂ) :
    stamp a A * stamp a A=stamp (a*a) (A*A) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,mul_mem_mul hx hy,mul_mul_mul_comm ..⟩
  intro hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hu
  rw [mul_mul_mul_comm]
  exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem stamp_invariant (ha : a≠0) :
    (∀ z∈stamp a A, c*z∈stamp a A) ↔ (∀ z∈A, c*z∈A) := by
  constructor
  · intro h z hz
    rw [←stamp_mem ha]
    rw [mul_assoc]
    exact h _ ((stamp_mem ha).mpr hz)
  intro h z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [←mul_assoc,stamp_mem ha]
  exact h _ hx

theorem power_square (E : Finset ℂ) (r : ℕ) :
    (E*E).image (·^r)=E.image (·^r)*E.image (·^r) := image_mul (powMonoidHom r)

theorem Template.unit (p : Template d A) : UnitSet A :=
  fun _ hx => roots_unit p.pos (p.sub hx)

theorem Template.nonempty (p : Template d A) : A.Nonempty :=
  card_pos.mp (by have := p.balance;omega)

theorem Template.square_sub (p : Template d A) : A*A⊆roots d := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [mem_roots p.pos,mul_pow,(mem_roots p.pos).mp (p.sub hx),
    (mem_roots p.pos).mp (p.sub hy),one_mul]

theorem Template.small (p : Template d A) (hd : d≤3) : A.card=1 := by
  have hb := p.balance
  have hu := card_le_card p.square_sub
  rw [card_roots p.pos] at hu
  by_contra! h
  have he : d=3 := by omega
  have hf : A*A=roots d := eq_of_subset_of_card_le p.square_sub (by rw [card_roots p.pos];omega)
  have hw := Complex.isPrimitiveRoot_exp d p.pos.ne'
  have hx := roots_unit p.pos ((mem_roots p.pos).mpr hw.pow_eq_one)
  refine hw.ne_one (by omega) (p.free _ (unit_ne hx) ?_)
  rw [hf]
  intro z hz
  rw [mem_roots p.pos,mul_pow,hw.pow_eq_one,one_mul]
  exact (mem_roots p.pos).mp hz

theorem Patch.project (p : Patch E a r h) (hd : h=r*d) :
    ∃ A, Template d A ∧ E=expand a r A ∧ E.card=A.card*r := by
  have ha := pow_ne_zero r (unit_ne p.anchor)
  let A := stamp (a^r)⁻¹ (E.image (·^r))
  have he : E.image (·^r)=stamp (a^r) A := by
    simp only [A,stamp,image_image,Function.comp_def,mul_assoc,inv_mul_cancel₀ ha,mul_one]
  have hf : (E*E).image (·^r)=stamp (a^r*a^r) (A*A) := by
    rw [power_square,he,stamp_square]
  have hn := mul_ne_zero ha ha
  have hc := p.period.count p.positive p.unit
  have hv := p.exact.periodic.count p.positive p.square_unit
  rw [he,stamp_card ha] at hc
  rw [hf,stamp_card hn] at hv
  have hp : 0<d := Nat.pos_of_mul_pos_left (hd ▸ p.pos)
  refine ⟨A,⟨hp,?_,?_,?_⟩,?_,hc⟩
  · intro x hx
    have hy := (stamp_mem ha).mpr hx
    rw [←he] at hy
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hy
    have hg := (mem_layer p.pos (unit_ne p.anchor)).mp (p.sub hz)
    rw [hd,pow_mul,hz',mul_pow,pow_mul] at hg
    apply (mem_roots hp).mpr
    exact mul_right_cancel₀ (pow_ne_zero _ ha) (hg.trans (one_mul _).symm)
  · apply Nat.eq_of_mul_eq_mul_right p.positive
    rw [add_mul,one_mul,mul_assoc,←hc,←hv,p.balance]
  · intro c hn' ht
    apply p.exact.trivial p.positive p.square_unit hn'
    rw [hf,stamp_invariant hn]
    exact ht
  rw [expand,←he,p.period.fill p.positive p.unit]

end Directions.BandGap.Lift.Drop.Tips
