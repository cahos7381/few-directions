module

public import Addenda.Counting.Corona28OppositePeriod

/-!
# Möbius formula for the antipode-free roots of a punctured support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


open ArithmeticFunction

theorem opposite_binary (hk : 0<k) (hd : d^k= -1) :
    (Bands.oppositeFree k d).card=
      ((Opposite.freeBits k d).filter (PeriodOne k)).card := by
  have hw : Bands.oppositeFree k d=
      ((Opposite.freeBits k d).filter (PeriodOne k)).image (decode k d) := by
    rw [Bands.oppositeFree,decode_bijection hk hd]
    ext Y
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨X,hx,rfl⟩,hf⟩
      obtain ⟨hs,hp⟩ := mem_filter.mp hx
      exact ⟨X,mem_filter.mpr ⟨Opposite.in_freeBits.mpr ⟨mem_powerset.mp hs,hf⟩,hp⟩,rfl⟩
    rintro ⟨X,hx,rfl⟩
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hs,hf⟩ := Opposite.in_freeBits.mp hx
    exact ⟨⟨X,mem_filter.mpr ⟨mem_powerset.mpr hs,hp⟩,rfl⟩,hf⟩
  rw [hw,card_image_of_injOn]
  intro X hX Y hY he
  have ht := congrArg (encode k) he
  rwa [encoded hk hd (Opposite.in_freeBits.mp (mem_filter.mp hX).1).1,
    encoded hk hd (Opposite.in_freeBits.mp (mem_filter.mp hY).1).1] at ht

/-- Reflection-fixed critical roots up to sign correspond to the antipode-free
ones. Here both signs are counted. This includes ranks one and two. -/
theorem opposite_count (hk : 0<k) (hd : d^k= -1) :
    ((Bands.oppositeFree k d).card : ℤ)=
      ∑ e∈k.divisors.filter Odd, moebius e * 2^((k/e+1)/2) := by
  have aux (e : ℕ) (he : e∈k.divisors) :
      (if Odd e then moebius e * 2^((k/e+1)/2) else 0)=
      ∑ X∈Opposite.freeBits k d, if Periodic X e then moebius e else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Opposite.periodic_count hk hd he]
    split <;> simp [mul_comm]
  rw [opposite_binary hk hd,sum_filter,sum_congr rfl aux,sum_comm,←sum_boole]
  symm
  exact sum_congr rfl fun X hx => selector hk (Opposite.in_freeBits.mp hx).1

def oppositeCount (k : ℕ) : ℕ :=
  (∑ e∈k.divisors.filter Odd, moebius e * 2^((k/e+1)/2)).toNat

theorem opposite_eq (hk : 0<k) (hd : d^k= -1) :
    oppositeCount k=(Bands.oppositeFree k d).card := by
  rw [oppositeCount,←opposite_count hk hd,Int.toNat_natCast]

theorem opposite_one : oppositeCount 1=2 := by
  rw [oppositeCount,Nat.divisors_one,show ({1}:Finset ℕ).filter Odd={1} by decide,
    sum_singleton,moebius_apply_one]
  decide

theorem opposite_two : oppositeCount 2=2 := by
  rw [oppositeCount,Nat.prime_two.divisors,show ({1,2}:Finset ℕ).filter Odd={1} by decide,
    sum_singleton,moebius_apply_one]
  decide

end Directions.Corona
