module

public import Lift30.Background.Rigidity.ShellProjectionFrequencies

/-!
# A collision on a line forces one injective projection from a pencil of planes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
variable [Fact p.Prime] {U V : G →+ ZMod p} {s t : ZMod p}

def pencil (U V : G →+ ZMod p) (k : ZMod p) : G →+ ZMod p := U+k • V

theorem pencil_apply (U V : G →+ ZMod p) (k : ZMod p) (x : G) :
    pencil U V k x=U x+k*V x := rfl

theorem through_point (a b s t : ZMod p) :
    (∑ k : ZMod p, if a+k*b=s+k*t then (1:ℤ) else 0)+(if b=t then 1 else 0)=
    1+(p:ℤ)*(if a=s ∧ b=t then 1 else 0) := by
  by_cases he : b=t
  · subst t
    by_cases h : a=s <;> simp [h,ZMod.card,add_comm]
  have ha (k : ZMod p) : a+k*b=s+k*t ↔ k=(s-a)/(b-t) := by
    rw [eq_div_iff (sub_ne_zero.mpr he),mul_sub]
    constructor <;> intro h <;> linear_combination h
  simp only [ha,he,and_false,ite_false,mul_zero,add_zero]
  simp

theorem frequency_pencil (B : Finset G) (U V : G →+ ZMod p) (s t : ZMod p) :
    (∑ k, frequency B (pencil U V k) (s+k*t))+frequency B V t=
      B.card+(p:ℤ)*((B.filter fun b => U b=s ∧ V b=t).card:ℤ) := by
  have he := sum_congr (s₁:=B) rfl (fun b _ => through_point (U b) (V b) s t)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,sum_const,sum_const,sum_const] at he
  simp only [nsmul_eq_mul,mul_one] at he
  unfold frequency
  rw [sum_comm]
  simp only [pencil_apply]
  rw [←sum_filter (p:=fun b => V b=t),sum_const,nsmul_eq_mul,mul_one]
  exact he

theorem partitionBy.line [Fintype G] (h : partitionBy A B) (h₀ : 0∈A)
    (hA : A.card=p) (hB : B.card=p^2)
    (hv : Function.Surjective V) (hm : ¬Set.InjOn V (↑A))
    (hp : ∀ k, Function.Surjective (pencil U V k))
    (hn : ∀ k, ¬Set.InjOn (pencil U V k) (↑A)) (s t : ZMod p) :
    (B.filter (fun b => U b=s ∧ V b=t)).card=1 := by
  have ho : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hf (φ : G →+ ZMod p) (hs : Function.Surjective φ) (hl : ¬Set.InjOn φ (↑A))
      (u : ZMod p) : frequency B φ u=(p:ℤ) := by
    apply mul_left_cancel₀ ho
    rw [h.uniform h₀ hA hs hl,hB,Nat.cast_pow,sq]
  have he := frequency_pencil B U V s t
  rw [sum_congr rfl (fun k _ => hf _ (hp k) (hn k) _),sum_const,nsmul_eq_mul,card_univ,
    ZMod.card,hf _ hv hm,hB,Nat.cast_pow,sq] at he
  have hk := mul_left_cancel₀ ho ((mul_one (p:ℤ)).trans (add_left_cancel he))
  exact_mod_cast hk.symm

theorem partitionBy.direction [Fintype G] (h : partitionBy A B) (h₀ : 0∈A)
    (hA : A.card=p) (hB : B.card=p^2)
    (hv : Function.Surjective V) (hm : ¬Set.InjOn V (↑A))
    (hp : ∀ k, Function.Surjective (pencil U V k))
    (hx : x∈B) (hy : y∈B) (hne : x≠y) (hu : U x=U y) (hw : V x=V y) :
    ∃ k, Set.InjOn (pencil U V k) (↑A) := by
  by_contra! hn
  obtain ⟨z,hz⟩ := card_eq_one.mp (h.line h₀ hA hB hv hm hp hn (U y) (V y))
  have ht (u) (hh : u∈B) (he : U u=U y) (hf : V u=V y) : u=z := by
    rw [←mem_singleton,←hz]
    exact mem_filter.mpr ⟨hh,he,hf⟩
  exact hne ((ht x hx hu hw).trans (ht y hy rfl rfl).symm)

end Shell.Flow

end Directions
