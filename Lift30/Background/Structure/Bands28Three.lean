module

public import Lift30.Background.Structure.Bands28Run

/-!
# Every three-phase obstruction is an arc or has an opposite pair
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

theorem three_products (a b c : ℂ) :
    ({a,b,c} : Finset ℂ)*{a,b,c}={a^2,b^2,c^2,a*b,a*c,b*c} := by
  ext z
  rw [mem_mul]
  constructor
  · rintro ⟨p,hp,q,hq,rfl⟩
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> simp [pow_two,mul_comm]
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨a,by simp,a,by simp,(pow_two _).symm⟩
  · exact ⟨b,by simp,b,by simp,(pow_two _).symm⟩
  · exact ⟨c,by simp,c,by simp,(pow_two _).symm⟩
  · exact ⟨a,by simp,b,by simp,rfl⟩
  · exact ⟨a,by simp,c,by simp,rfl⟩
  exact ⟨b,by simp,c,by simp,rfl⟩

def five (v : ℂ) : Finset ℂ := {1,-1,v,-v,v^2}

theorem split_product (v : ℂ) :
    ({1,-1,v} : Finset ℂ)*{1,-1,v}=five v := by
  rw [three_products]
  ext z
  simp [five]
  tauto

theorem two_ne (hv : v^4≠1) : v^2≠1 ∧ v^2≠-1 := by
  constructor <;> intro he <;> apply hv <;> rw [show 4=2*2 by decide,pow_mul,he] <;> norm_num

theorem four_ne (hv : v^4≠1) : v≠1 ∧ v≠-1 := by
  constructor <;> rintro rfl <;> norm_num at hv

theorem opp_ne (hv : v≠0) : v≠-v := by
  intro he
  exact hv (by linear_combination he/2)

theorem five_size (hn : v≠0) (hv : v^4≠1) : (five v).card=5 := by
  obtain ⟨h₁,h₂⟩ := two_ne hv
  obtain ⟨h₃,h₄⟩ := four_ne hv
  have h₅ : v^2≠v := by
    intro h
    exact h₃ (mul_left_cancel₀ hn (by rw [←pow_two,h,mul_one]))
  have h₆ : v^2≠-v := by
    intro h
    exact h₄ (mul_left_cancel₀ hn (by rw [←pow_two,h,mul_neg_one]))
  have hh : (1:ℂ)≠-1 := by norm_num
  have ha : -v ≠ 1 := fun h => h₄ (neg_eq_iff_eq_neg.mp h)
  simp [five,h₁.symm,h₂.symm,h₄.symm,h₅.symm,h₆.symm,hh,ha.symm,
    opp_ne hn,neg_eq_iff_eq_neg,Ne.symm h₃]

theorem five_small (hv : v^4=1) : (five v).card≤4 := by
  have hx : (v^2)^2=(1:ℂ)^2 := by rw [←pow_mul];norm_num [hv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h
  all_goals
    have ht : five v⊆{1,-1,v,-v} := by intro z hz; simp [five,h] at hz ⊢;tauto
    exact (card_le_card ht).trans card_le_four

theorem split_info (hs : SplitForm X) : X.card=3 ∧ Obstruction X := by
  obtain ⟨a,v,ha,hv,hd,rfl⟩ := hs
  have hc : ({1,-1,v} : Finset ℂ).card=3 :=
    card_eq_three.mpr ⟨1,-1,v,by norm_num,(four_ne hd).1.symm,(four_ne hd).2.symm,rfl⟩
  refine ⟨by rw [shift_size (unit_ne ha),hc],rotate ha ?_⟩
  refine ⟨?_,by omega,?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [hv]
  · rw [split_product,five_size (unit_ne hv) hd,hc]
  rw [hc]
  intro ht
  have := ht 1 (by simp) (-1) (by simp)
  norm_num at this

theorem opposite (hs : Obstruction X) (hc : X.card=3) (he : X={a,-a,c}) :
    SplitForm X := by
  have ha := hs.unit a (by rw [he];simp)
  have h := unit_ne ha
  have hv := hs.unit c (by rw [he];simp)
  have ht : X=shift a {1,-1,c/a} := by
    rw [he]
    simp [shift,mul_div_cancel₀ _ h]
  refine ⟨a,c/a,ha,by rw [norm_div,hv,ha,div_one],?_,ht⟩
  intro hz
  have hx := hs.width
  rw [hc,ht,shift_product,shift_size (pow_ne_zero _ h),split_product] at hx
  have := five_small hz
  omega

theorem three (hs : Obstruction X) (hc : X.card=3) :
    RunForm X 3 ∨ SplitForm X := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ha := unit_ne (hs.unit a (by rw [he];simp))
  have hb := unit_ne (hs.unit b (by rw [he];simp))
  have hd := unit_ne (hs.unit c (by rw [he];simp))
  by_cases h₁ : a^2=b^2
  · have h := (sq_eq_sq_iff_eq_or_eq_neg.mp h₁.symm).resolve_left hab.symm
    exact .inr (opposite hs hc (a:=a) (c:=c) (by rw [he,h]))
  by_cases h₂ : a^2=c^2
  · have h := (sq_eq_sq_iff_eq_or_eq_neg.mp h₂.symm).resolve_left hac.symm
    exact .inr (opposite hs hc (a:=a) (c:=b) (by rw [he,h];ext z;simp;tauto))
  by_cases h₃ : b^2=c^2
  · have h := (sq_eq_sq_iff_eq_or_eq_neg.mp h₃.symm).resolve_left hbc.symm
    exact .inr (opposite hs hc (a:=b) (c:=a) (by rw [he,h];ext z;simp;tauto))
  by_cases h₄ : b^2=a*c
  · exact .inl (middle hs hc he h₄)
  by_cases h₅ : a^2=b*c
  · exact .inl (middle hs hc (by rw [he];ext z;simp;tauto) h₅)
  by_cases h₆ : c^2=a*b
  · exact .inl (middle hs hc (by rw [he];ext z;simp;tauto) h₆)
  have ht := hs.width
  rw [hc,he,three_products] at ht
  have aa : a^2≠a*b := by rw [pow_two];exact mt (mul_left_cancel₀ ha) hab
  have ab : a^2≠a*c := by rw [pow_two];exact mt (mul_left_cancel₀ ha) hac
  have ba : b^2≠a*b := by rw [pow_two];exact mt (mul_right_cancel₀ hb) hab.symm
  have bb : b^2≠b*c := by rw [pow_two];exact mt (mul_left_cancel₀ hb) hbc
  have ca : c^2≠a*c := by rw [pow_two];exact mt (mul_right_cancel₀ hd) hac.symm
  have cb : c^2≠b*c := by rw [pow_two];exact mt (mul_right_cancel₀ hd) hbc.symm
  have uv : a*b≠a*c := mt (mul_left_cancel₀ ha) hbc
  have uw : a*b≠b*c := by rw [mul_comm a];exact mt (mul_left_cancel₀ hb) hac
  have vw : a*c≠b*c := mt (mul_right_cancel₀ hd) hab
  simp [h₁,h₂,h₃,h₄,h₅,h₆,aa,ab,ba,bb,ca,cb,uv,uw,vw] at ht

end Bands
end Directions
