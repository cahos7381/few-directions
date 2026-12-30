module

public import Addenda.Results.JamisonAngleGrid

/-!
# An elementary count of positive integers avoiding a finite set of primes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


def primes (P : Finset ℕ) := ∀ p∈P,Nat.Prime p

def sift (P : Finset ℕ) (a : ℕ) :=
  (Icc 1 a).filter fun k => ∀ p∈P,¬p∣k

theorem mem_sift : k∈sift P a ↔ 0<k ∧ k≤a ∧ ∀ p∈P,¬p∣k := by
  simp only [sift,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

theorem without (P : Finset ℕ) (p a : ℕ) :
    sift (insert p P) a=(sift P a).filter (fun x => ¬p∣x) := by
  ext x
  simp only [mem_sift,mem_filter,forall_mem_insert]
  tauto

theorem multiples (hp : Nat.Prime p) (hn : p∉P) (hP : primes P) (a : ℕ) :
    (sift P a).filter (fun k => p∣k)=(sift P (a/p)).image (fun k => k*p) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.mul_comm] at *
    obtain ⟨h₁,h₂,h₃⟩ := mem_sift.mp hx
    exact ⟨k,mem_sift.mpr ⟨(Nat.pos_of_mul_pos_right h₁),(Nat.le_div_iff_mul_le hp.pos).mpr h₂,
      fun q hq h => h₃ q hq (dvd_mul_of_dvd_left h _)⟩,rfl⟩
  rintro ⟨k,hk,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_sift.mp hk
  refine ⟨mem_sift.mpr ⟨Nat.mul_pos h₁ hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp h₂,?_⟩,
    dvd_mul_left p k⟩
  intro q hq hd
  have he := ((hP q hq).dvd_mul.mp hd).resolve_left (h₃ q hq)
  exact hn ((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp he ▸ hq)

theorem count_step (hp : Nat.Prime p) (hn : p∉P) (hP : primes P) (a : ℕ) :
    (sift (insert p P) a).card+(sift P (a/p)).card=(sift P a).card := by
  have hh := card_filter_add_card_filter_not (s:=sift P a) (fun k => p∣k)
  have hi : Function.Injective (fun k : ℕ => k*p) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h
  rw [multiples hp hn hP,card_image_of_injective _ hi,←without,add_comm] at hh
  exact hh

end AngleSieve

end Directions
