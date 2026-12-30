module

public import Addenda.Counting.Critical28Compute

/-!
# An aperiodic unsolvable support in every nontrivial rank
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


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e i l : ℕ} {o f : Bool}

/-- A single positive label and a full negative layer. -/
def impossibleSet (q : ℕ) := insert 1 (Phase.lift q {-1})

theorem impossible_mem (hq : 0<q) :
    x∈impossibleSet q ↔ x=1 ∨ x^q= -1 := by
  rw [impossibleSet,mem_insert,mem_lift hq,mem_singleton]

theorem negative_unit : UnitSet {-1} := by
  intro x hx
  rw [mem_singleton.mp hx,norm_neg,norm_one]

theorem impossible_size (hq : 0<q) : (impossibleSet q).card=q+1 := by
  have hn : (1:ℂ)∉Phase.lift q {-1} := by
    rw [mem_lift hq,mem_singleton,one_pow]
    norm_num
  rw [impossibleSet,card_insert_of_notMem hn,card_lift hq negative_unit,card_singleton,one_mul]

theorem impossible_rigid (hq : 2≤q) : RigidChoice (impossibleSet q) := by
  have hp : 0<q := by omega
  intro a ha
  have hm := ha _ ((impossible_mem hp).mpr (.inl rfl))
  rw [mul_one,impossible_mem hp] at hm
  rcases hm with he|he
  · exact he
  have hn : a≠0 := by intro h;rw [h,zero_pow (by omega)] at he;norm_num at he
  have hi (x : ℂ) (hx : x∈Phase.lift q {-1}) : a*x=1 := by
    have hv := ha _ (mem_insert_of_mem hx)
    have ht := mem_singleton.mp ((mem_lift hp).mp hx)
    rw [impossible_mem hp,mul_pow,he,ht] at hv
    norm_num at hv
    exact hv
  have hl : (Phase.lift q {-1}).card≤1 :=
    card_le_one_iff.mpr fun hx hy => mul_left_cancel₀ hn ((hi _ hx).trans (hi _ hy).symm)
  rw [card_lift hp negative_unit,card_singleton,one_mul] at hl
  omega

theorem impossible_small (hq : 0<q) (s : Solution A (impossibleSet q)) : A.card≤2 := by
  by_contra! hl
  have hxy : (1:ℂ)∈A*A := s.labels.symm.subset ((impossible_mem hq).mpr (Or.inl rfl))
  obtain ⟨x,hx,y,hy,h⟩ := mem_mul.mp hxy
  obtain ⟨z,hz,hz'⟩ : ∃ z∈A, z∉({x,y} : Finset ℂ) := by
    by_contra! hh
    have he := card_le_card (show A⊆({x,y} : Finset ℂ) from hh)
    have hb := card_insert_le x ({y} : Finset ℂ)
    rw [card_singleton] at hb
    omega
  rw [mem_insert,mem_singleton,not_or] at hz'
  have prod {u v : ℂ} (hu : u∈A) (hv : v∈A) : u*v=1 ∨ (u*v)^q= -1 :=
    (impossible_mem hq).mp (s.labels.subset (mul_mem_mul hu hv))
  have hu (u : ℂ) (hh : u∈A) (he : (u*u)^q=1) : u*u=1 := by
    have hd := prod hh hh
    rw [he] at hd
    norm_num at hd
    exact hd
  have hv := (prod hx hz).resolve_left
    (fun he => hz'.2 (mul_left_cancel₀ (unit_ne (s.unit _ hx)) (he.trans h.symm)))
  have hw := (prod hy hz).resolve_left
    (fun he => hz'.1 (mul_left_cancel₀ (unit_ne (s.unit _ hy)) (he.trans ((mul_comm y x).trans h).symm)))
  have he : z*z=1 := by
    apply hu _ hz
    have hh := congrArg₂ (· * ·) hv hw
    rwa [←mul_pow,mul_mul_mul_comm,h,one_mul,neg_mul_neg,one_mul] at hh
  have hs : A⊆roots 2 := by
    intro t ht
    rw [mem_roots (by decide),pow_two]
    rcases prod hz ht with hh|hh
    · rw [mul_left_cancel₀ (unit_ne (s.unit _ hz)) (hh.trans he.symm),he]
    apply hu _ ht
    have hr := congrArg₂ (· * ·) hh hh
    rwa [←mul_pow,mul_mul_mul_comm,he,one_mul,neg_mul_neg,one_mul] at hr
  have := card_le_card hs
  rw [card_roots (by decide)] at this
  omega

theorem zero_example (hk : 3≤k) :
    ∃ T : Finset ℂ, UnitSet T ∧ RigidChoice T ∧ 2*k=T.card+1 ∧ (catalogue T).card=0 := by
  let q := 2*k-2
  have hp : 2≤q := by unfold q;omega
  have hv : 0<q := by omega
  have hu : UnitSet (impossibleSet q) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact norm_one
    exact negative_unit.lifted hv _ hx
  have hw : 2*k=(impossibleSet q).card+1 := by rw [impossible_size hv];unfold q;omega
  refine ⟨_,hu,impossible_rigid hp,hw,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro A hA
  have s := (in_catalogue hu ⟨k-1,by omega⟩).mp hA
  have := impossible_small hv s
  have := s.width
  omega


end Critical

end Bands
end Directions
