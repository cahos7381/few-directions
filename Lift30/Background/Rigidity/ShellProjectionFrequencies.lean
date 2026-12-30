module

public import Lift30.Background.Rigidity.ShellProjectionDilate

/-!
# Averaging projections over the nonzero residue classes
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
variable [Fact p.Prime]

def frequency (B : Finset G) (φ : G →+ ZMod p) (t : ZMod p) : ℤ :=
  ∑ b∈B, if φ b=t then (1:ℤ) else 0

theorem frequency_at (B : Finset G) (φ : G →+ ZMod p) (t : ZMod p) :
    frequency B φ t=((B.filter (fun b => φ b=t)).card:ℤ) := by
  rw [frequency,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem frequency_sum (B : Finset G) (φ : G →+ ZMod p) :
    ∑ t, frequency B φ t=(B.card:ℤ) := by
  unfold frequency
  rw [sum_comm]
  simp

theorem frequency_line (B : Finset G) (φ : G →+ ZMod p) (t : ZMod p) {d : ZMod p}
    (hd : d≠0) :
    ∑ k, frequency B φ (t+k*d)=(B.card:ℤ) := by
  rw [←frequency_sum B φ]
  exact Fintype.sum_equiv ((Equiv.mulRight₀ d hd).trans (Equiv.addLeft t)) _ _ (fun _ => rfl)

variable [Fintype G] {φ : G →+ ZMod p}

theorem frequency_univ (hs : Function.Surjective φ) (t u : ZMod p) :
    frequency univ φ t=frequency univ φ u := by
  obtain ⟨x,hx⟩ := hs (u-t)
  unfold frequency
  apply Fintype.sum_equiv (Equiv.addRight x)
  intro y
  change _=if φ (y+x)=u then _ else _
  rw [map_add,hx,add_sub_left_comm]
  simp [sub_eq_zero]

variable (h : partitionBy A B) (h₀ : 0∈A) (hA : A.card=p)
include h h₀ hA

omit h₀ in
theorem partitionBy.constant (hs : Function.Surjective φ) (t : ZMod p) :
    frequency univ φ t=(B.card:ℤ) := by
  have he := frequency_sum (univ : Finset G) φ
  rw [sum_congr rfl (fun a _ => frequency_univ hs a t),sum_const,nsmul_eq_mul,card_univ,
    ZMod.card,card_univ,←h.count,hA,Nat.cast_mul] at he
  exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero : (p:ℤ)≠0) he

theorem partitionBy.sample (hs : Function.Surjective φ) {k : ZMod p} (hk : k≠0)
    (t u : ZMod p) : (∑ a∈A, frequency B φ (t+k*(u-φ a)))=(B.card:ℤ) := by
  have he := h.weights h₀ hA hk (fun b => if φ b=t+k*u then 1 else 0)
  have hh := h.constant hA hs (t+k*u)
  rw [←hh,frequency,←he]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [map_add,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_sub,←add_sub_assoc]
  simp only [eq_sub_iff_add_eq]

theorem partitionBy.uniform (hs : Function.Surjective φ) (hm : ¬Set.InjOn φ (↑A))
    (t : ZMod p) : p*frequency B φ t=(B.card:ℤ) := by
  have hl : (A.image φ).card<(univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    exact lt_of_lt_of_eq (lt_of_le_of_ne card_image_le (mt card_image_iff.mp hm)) hA
  obtain ⟨u,-,hu⟩ := exists_mem_notMem_of_card_lt_card hl
  have ha (a) (ha : a∈A) : u-φ a≠0 :=
    sub_ne_zero.mpr (fun he => hu (mem_image.mpr ⟨a,ha,he.symm⟩))
  let v := fun k : ZMod p => ∑ a∈A, frequency B φ (t+k*(u-φ a))
  have he : (∑ k, (v k-(B.card:ℤ)))=v 0-(B.card:ℤ) := by
    exact sum_eq_single_of_mem _ (mem_univ 0)
      (fun k _ hk => sub_eq_zero.mpr (h.sample h₀ hA hs hk t u))
  rw [sum_sub_distrib] at he
  have hh : ∑ k, v k=(p:ℤ)*B.card := by
    unfold v
    rw [sum_comm,sum_congr rfl (fun a h => frequency_line B φ t (ha a h)),
      sum_const,nsmul_eq_mul,hA]
  rw [hh,sum_const,nsmul_eq_mul,card_univ,ZMod.card,sub_self] at he
  simpa [v,hA,nsmul_eq_mul] using (sub_eq_zero.mp he.symm)

end Shell.Flow

end Directions
