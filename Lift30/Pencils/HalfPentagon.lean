/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDiagram

/-!
# The pentagon normal form of a maximal strict expansion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {R : ℂ → ℂ → Prop}
    {w a b c x y z l r u A B : ℂ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

def pentagon (w u b : ℂ) : Finset (ℂ × ℂ) :=
  {(1,1),((u^3)⁻¹,w*b),(u^3,w^2/b),(u,-(w/b)),(u⁻¹,-(w^2*b))}

theorem pentagon_size (w b : ℂ) (hd : 0<d) (hc : Nat.Coprime 6 d) (hu : u∈roots d)
    (hn : u≠1) : (pentagon w u b).card=5 := by
  have hp {n : ℕ} (he : n.Coprime d) : u^n≠1 := by
    intro h
    exact hn ((pow_eq_one_iff_of_coprime he).mp ⟨h,(mem_roots hd).mp hu⟩)
  have h₂ := Nat.Coprime.of_dvd_left (by decide : 2∣6) hc
  have h₃ := hp (Nat.Coprime.of_dvd_left (by decide : 3∣6) hc)
  have h₄ := hp (show Nat.Coprime 4 d from h₂.pow_left 2)
  have nz := unit_ne (roots_unit hd hu)
  have r₁ : u⁻¹≠1 := by simpa using hn
  have r₂ : (u^3)⁻¹≠1 := by simpa using h₃
  have p₁ : u≠u⁻¹ := by
    intro h
    exact hp h₂ (by rw [sq];exact (congrArg (u*·) h).trans (mul_inv_cancel₀ nz))
  have p₂ : u^3≠u := by
    intro h
    exact hp h₂ (mul_right_cancel₀ nz (h.trans (one_mul _).symm))
  have p₃ : u^3≠u⁻¹ := by
    intro h
    exact h₄ (by rw [pow_succ,h,inv_mul_cancel₀ nz])
  have p₄ : (u^3)⁻¹≠u^3 := by
    intro h
    apply hp hc
    rw [show (6:ℕ)=3*2 by decide,pow_mul,sq]
    exact (congrArg (u^3 * ·) h.symm).trans (mul_inv_cancel₀ (pow_ne_zero _ nz))
  have p₅ : (u^3)⁻¹≠u := fun h => p₃ ((inv_inv _).symm.trans (congrArg Inv.inv h))
  have p₆ : (u^3)⁻¹≠u⁻¹ := inv_injective.ne p₂
  simp [pentagon,hn.symm,r₁.symm,r₂.symm,h₃.symm,p₁,p₂,p₃,p₄,p₅,p₆]

theorem Diagram.shape (p : Diagram d F R w a b c x y z l r) (h : Five d F R) :
    ∃ u b : ℂ, u∈roots d ∧ u≠1 ∧ (b=u ∨ b=u⁻¹) ∧ F.Holds (-x) (-a) ∧
      ∀ t∈pentagon w u b,R (x*t.1) (a*t.2) := by
  have hx := unit_ne (roots_unit h.pos p.center.input)
  have ha := unit_ne (roots_unit h.pos p.center.direct)
  have hb := unit_ne (roots_unit h.pos p.first.direct)
  have hl := unit_ne (roots_unit h.pos p.third.input)
  have hy := unit_ne (roots_unit h.pos p.first.input)
  obtain ⟨hop,hp,hq⟩ := p.pairs h
  obtain ⟨hv,ht⟩ := p.determined h
  have hu : l/x∈roots d := by
    rw [mem_roots h.pos,div_pow,(mem_roots h.pos).mp p.third.input,
      (mem_roots h.pos).mp p.center.input,div_one]
  have hn : l/x≠1 := by
    intro he
    rw [he,one_pow,inv_one,div_eq_one_iff_eq hx] at hv
    exact distinct_labels h.pos h.coprime (sixth_of_third p.hooks.left.cubic)
      (one_mem_roots (by decide)) p.first.direct p.center.direct (p.primitive.ne_one (by decide))
      (h.proper.unique p.first.holds (by rw [hv];exact p.center.holds))
  have hc : a/(b/a)=c := by
    field_simp [ha,hb]
    exact p.product
  refine ⟨l/x,b/a,hu,hn,ht,hop,fun t h₀ => ?_⟩
  simp only [pentagon,mem_insert,mem_singleton] at h₀
  rcases h₀ with rfl|rfl|rfl|rfl|rfl
  · simpa using p.center.seen
  · rw [←hv,mul_div_cancel₀ _ hx,mul_left_comm,mul_div_cancel₀ _ ha]
    exact p.first.seen
  · have hz : x*(l/x)^3=z := by
      have hg : (l/x)^3=(y/x)⁻¹ := by rw [hv,inv_inv]
      rw [hg,inv_div];field_simp [hy];linear_combination -hp
    rw [hz,←mul_div_assoc,mul_comm a,mul_div_assoc,hc]
    exact p.second.seen
  · have hg : a*(-(w/(b/a)))= -w*c := by
      rw [mul_neg,←mul_div_assoc,mul_comm a,mul_div_assoc,hc,neg_mul]
    rw [mul_div_cancel₀ _ hx,hg];exact p.third.seen
  have hg : x*(l/x)⁻¹=r := by rw [inv_div];field_simp [hl];linear_combination -hq
  rw [hg,mul_neg,mul_left_comm,mul_div_cancel₀ _ ha,←neg_mul];exact p.fourth.seen

end Residue
end HalfFan

end Directions.BandGap.Lift

