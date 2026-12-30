module

public import Addenda.Counting.Critical28Blank

/-!
# All terminal integer rules are attainable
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

variable {e i l : ℕ} {o : Bool}

theorem primitive_positive (hk : 0<k) : 0<primitiveCount k := by
  rw [primitive_eq hk]
  by_cases hh : 8≤k
  · exact lt_of_lt_of_le (by positivity) (half_words hh)
  have h := reserve hk
  have : lossBound k<2^k := by interval_cases k <;> decide
  omega

theorem build_puncture (hk : 2≤k) (hd : 2*k∣n) (hc : o=true → 2*k<n) :
    Built (hole k 1) n o k (primitiveCount k) := by
  have hp : 0<k := by omega
  have h₁ := one_mem_roots (show 0<2*k by omega)
  have hu := hole_unit hp 1
  have hw := hole_size hp h₁
  have hx (x : ℂ) (h : x∈hole k 1) : x^(2*k)=1 :=
    (mem_roots (by omega)).mp (mem_erase.mp h).2
  have hv : Punctured (hole k 1) k := by
    apply to_hole hp hw hu
    intro x hf
    obtain ⟨u,hu',v,hv',rfl⟩ := mem_div.mp hf
    rw [mem_roots (by omega),div_pow,hx _ hu',hx _ hv',div_one]
  refine built hu (hole_rigid hp h₁) hw.symm ?_ (primitive_positive hp) (notMem_erase _ _) ?_ ?_
  · rw [primitive_eq hp,hv.card hp]
  · intro x h
    obtain ⟨l,rfl⟩ := hd
    rw [pow_mul,hx _ h,one_pow]
  intro hf
  have ht := hc hf
  have he := Apex.edge_root (show 0<n by omega)
  exact ⟨by omega,_,he,fun hh => he.pow_ne_one_of_pos_of_lt (by omega) ht (hx _ hh)⟩

theorem build_long (hk : 2≤k) (hf : n=0 ∨ 2*k<n) (hd : o=true → 0<n) :
    ∃ T, Built T n o k 2 ∧ LongTest T k := by
  let q := if n=0 then 2*k+1 else n
  have hq : 2*k<q := by unfold q;split <;> omega
  let v := Apex.edge q
  have hv : IsPrimitiveRoot v q := Apex.edge_root (by omega)
  have hu : ‖v‖=1 := hv.norm'_eq_one (by omega)
  have hx := unit_ne hu
  have hd' : Distinct v (2*k+1) :=
    fun _ hi hj => hv.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  let T := shift v (arc v (2*k-1))
  have hT (x : ℂ) (h : x∈T) : ∃ j, 0<j ∧ j<2*k ∧ v^j=x := by
    obtain ⟨y,hy,rfl⟩ := mem_shift.mp h
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
    exact ⟨j+1,by omega,by omega,pow_succ' ..⟩
  have ht : UnitSet T := by
    intro x hh
    obtain ⟨j,-,-,rfl⟩ := hT _ hh
    rw [norm_pow,hu,one_pow]
  have hr : RigidChoice T :=
    rigid_shift hx (arc_aperiodic (by omega) hx (fun j hj hj' => hd' j hj (by omega)))
  have hw : 2*k=T.card+1 := by
    rw [show T=shift v (arc v (2*k-1)) from rfl,shift_size hx,hd'.card hx (by omega)]
    omega
  have hl : LongTest T k := by
    obtain ⟨ha,hb⟩ := first_terms (T:=T) hk hx (v:=v) rfl
    exact ⟨_,ha,_,hb,hd',rfl⟩
  refine ⟨T,built ht hr hw (hl.count ht hr hw hk) (by decide) ?_ ?_ ?_,hl⟩
  · intro h
    obtain ⟨j,hj,hj',he⟩ := hT _ h
    exact hd' j hj (by omega) he
  · intro x h
    by_cases hn : n=0
    · rw [hn,pow_zero]
    obtain ⟨j,-,-,rfl⟩ := hT _ h
    have he : v^n=1 := by simpa [q,hn] using hv.pow_eq_one
    rw [←pow_mul,mul_comm,pow_mul,he,one_pow]
  intro h
  have hn := hd h
  have he : q=n := by simp [q,show n≠0 by omega]
  refine ⟨by omega,v⁻¹,he ▸ hv.inv,?_⟩
  intro hh
  obtain ⟨j,hj,hj',he'⟩ := hT _ hh
  apply hv.pow_ne_one_of_pos_of_lt (l:=j+1) (by omega) (by omega)
  rw [pow_succ,he',inv_mul_cancel₀ hx]


end Critical

end Bands
end Directions
