module

public import Directions.Conic.WireSelect

/-!
# A sweep of distinct conics with selected consecutive edges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L : ℕ}

abbrev Bar := Sigma fun _ : Finset ℂ => ℂ × ℂ

def bars (P : Finset ℂ) (U : Finset (Finset ℂ)) := U.sigma (chosen P)

structure Survey (P : Finset ℂ) (U : Finset (Finset ℂ)) where
  reg : Regular P
  G : Board P
  full : ∀ X∈U, Full P X

variable {v₀ v₁ : Bar} {D : Finset Bar}

theorem part_bar (hv : v₀∈bars P U) :
    v₀.1∈U ∧ v₀.2∈chosen P v₀.1 := mem_sigma.mp hv

theorem ends_mem (he : e₁∈chosen P X) :
    e₁.1∈X ∧ e₁.2∈X ∧ e₁.1.re < e₁.2.re ∧ EmptyArc P (branch P X) e₁.1 e₁.2 := by
  obtain ⟨he,hh,_,hg⟩ := mem_filter.mp he
  exact ⟨(mem_product.mp he).1,(mem_product.mp he).2,hh,hg⟩

namespace Survey
variable (σ : Survey P U)

def src (v : Bar) := σ.G.col v.2.1
def dst (v : Bar) := σ.G.col v.2.2

def table : Frame U :=
  ⟨fun _ => 1,fun X i => (branch P X).height (σ.G.read i).re,
    fun i => Real.exp (σ.G.read i).im⟩

theorem mass : σ.table.mass=U.card := by simp [Frame.mass,table]

theorem stable : σ.table.Stable P.card 78 :=
  fun _ _ _ _ => Branch.stable _ _ σ.G.nd _

include σ

theorem bars_large (h : ∀ X∈U,R≤(lamps P X).card) : U.card*R ≤ 4*(bars P U).card := by
  rw [bars,card_sigma,mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun X hx => (h X hx).trans (chosen_lower σ.reg (σ.full _ hx))

theorem member (hv : v₀∈bars P U) : v₀.2.1∈P ∧ v₀.2.2∈P := by
  obtain ⟨hx,hh⟩ := part_bar hv
  obtain ⟨ha,hb,_⟩ := ends_mem hh
  exact ⟨(σ.full _ hx).sub ha,(σ.full _ hx).sub hb⟩

theorem columns (hv : v₀∈bars P U) : σ.src v₀ < σ.dst v₀ ∧ σ.dst v₀<P.card :=
  ⟨σ.G.less (σ.member hv).1 (σ.member hv).2 (ends_mem (part_bar hv).2).2.2.1,
    σ.G.bound _ (σ.member hv).2⟩

theorem both (hv : v₀∈bars P U) : σ.table.h v₀.1 (σ.src v₀)=σ.table.y (σ.src v₀) ∧
    σ.table.h v₀.1 (σ.dst v₀)=σ.table.y (σ.dst v₀) := by
  have he := (ends_mem (part_bar hv).2).2.2.2
  simp only [table,src,dst,σ.G.right _ (σ.member hv).1,σ.G.right _ (σ.member hv).2]
  exact ⟨he.1,he.2.1⟩

theorem one_origin (hx : X∈U) (he : e₁∈chosen P X) (hf : e₂∈chosen P X)
    (h : e₁.1=e₂.1) : e₁=e₂ := by
  obtain ⟨_,h₁,h₂,h₃⟩ := ends_mem he
  obtain ⟨_,h₄,h₅,h₆⟩ := ends_mem hf
  have hs := (σ.full _ hx).sub
  rw [h] at h₂ h₃
  apply Prod.ext h
  rcases lt_trichotomy e₁.2.re e₂.2.re with hl|hl|hl
  · exact (h₆.2.2 _ (hs h₁) h₃.2.1 (.inl ⟨h₂,hl⟩)).elim
  · exact σ.reg.sep (hs h₁) (hs h₄) hl
  exact (h₃.2.2 _ (hs h₄) h₆.2.1 (.inl ⟨h₅,hl⟩)).elim

theorem follow (hx : X∈U) (he : e₁∈chosen P X) (hf : e₂∈chosen P X)
    (h : σ.G.col e₁.1<σ.G.col e₂.1) : σ.G.col e₁.2≤σ.G.col e₂.1 := by
  have hs := (σ.full _ hx).sub
  obtain ⟨ha,hb,_,hc⟩ := ends_mem he
  obtain ⟨hd,_,_,hg⟩ := ends_mem hf
  have h₁ : e₁.1.re<e₂.1.re := by
    rcases lt_trichotomy e₁.1.re e₂.1.re with hl|hl|hl
    · exact hl
    · exact (h.ne (congrArg _ (σ.reg.sep (hs ha) (hs hd) hl))).elim
    exact (h.not_gt (σ.G.less (hs hd) (hs ha) hl)).elim
  rcases le_or_gt e₁.2.re e₂.1.re with hh|hh
  · rcases hh.eq_or_lt with hl|hl
    · exact (congrArg _ (σ.reg.sep (hs hb) (hs hd) hl)).le
    exact (σ.G.less (hs hb) (hs hd) hl).le
  exact (hc.2.2 _ (hs hd) hg.1 (.inl ⟨h₁,hh⟩)).elim

end Survey

end Wiring

end Directions
