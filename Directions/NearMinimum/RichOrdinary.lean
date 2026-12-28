module

public import Directions.NearMinimum.RichPaper
public import Directions.NearMinimum.SweepScale

/-!
# Distinct conic and line traces satisfy the four-intersection condition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


open Directions.ST

theorem trace.eqn (h : trace O X) : ∃ z : Coeff, z ≠ 0 ∧ locus O z = X := by
  rcases h with ⟨_,q,hq,h⟩|⟨l,h⟩
  · exact ⟨q,hq,h.symm⟩
  refine ⟨![0,0,0,l.re,-1,-l.im],fun h₁ => ?_,?_⟩
  · have he : (-1:ℝ) = 0 := congrFun h₁ 4
    norm_num at he
  rw [h]
  apply filter_congr
  intro p _
  change quadValue 0 0 0 l.re (-1) (-l.im) p = 0 ↔ ST.val l p.re = p.im
  unfold quadValue ST.val
  constructor <;> intro h' <;> linarith

theorem trace.five (hx : trace O X) (hy : trace O Y) (hc : 5 ≤ (X ∩ Y).card) :
    X = Y := by
  rcases hx with ⟨hg,q,hq,rfl⟩|⟨l,rfl⟩ <;> rcases hy with ⟨hG,u,hu,rfl⟩|⟨m,rfl⟩
  · have ha := hg.mono (inter_subset_left (s₂:=locus O u))
    have hx (p) (hp : p ∈ locus O q ∩ locus O u) : eval p q = 0 :=
      (mem_filter.mp (mem_inter.mp hp).1).2
    have hy (p) (hp : p ∈ locus O q ∩ locus O u) : eval p u = 0 :=
      (mem_filter.mp (mem_inter.mp hp).2).2
    apply Subset.antisymm
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,Scene.extends_zero hq ha hc hy hx h⟩
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,Scene.extends_zero hu ha hc hx hy h⟩
  · have hh := Loose.line_size (hg.mono (inter_subset_left (s₂:=O.filter (Hit m)))) (l:=m)
      (fun p h => (mem_filter.mp (mem_inter.mp h).2).2)
    omega
  · have hh := Loose.line_size (hG.mono (inter_subset_right (s₁:=O.filter (Hit l)))) (l:=l)
      (fun p h => (mem_filter.mp (mem_inter.mp h).1).2)
    omega
  obtain ⟨p,hp,q,hq,h⟩ := one_lt_card.mp (show 1 < (O.filter (Hit l) ∩ O.filter (Hit m)).card by omega)
  obtain ⟨hl,hm⟩ := mem_inter.mp hp
  obtain ⟨hl',hm'⟩ := mem_inter.mp hq
  rw [line_unique (mem_filter.mp hl).2 (mem_filter.mp hl').2 (mem_filter.mp hm).2 (mem_filter.mp hm').2 h]


theorem traces_power {F : Finset (Finset ℂ)} (h : ∀ X ∈ F, trace O X) :
    ((∑ X ∈ F, X.card)-1280*(O.card+F.card))^9 ≤ 8192^9*O.card^5*F.card^8 := by
  choose! q hq hq' using fun X hx => (h X hx).eqn
  have hh : Sweep.Ordinary F O q := by
    refine ⟨hq,?_⟩
    intro X hx Y hy hne
    rw [hq' _ hx,hq' _ hy]
    exact Nat.le_of_not_gt fun hc => hne ((h _ hx).five (h _ hy) hc)
  have he : ∑ X ∈ F, (locus O (q X)).card = ∑ X ∈ F, X.card :=
    sum_congr rfl fun X hx => by rw [hq' _ hx]
  simpa only [he] using hh.incidence

theorem ninth : Estimate 9 1 5 32768 := by
  intro O U T _ ht hq hl
  have h := traces_power (O:=O) (F:=U) (fun X hx => (hl X hx).1)
  have hh := sum_lower (F:=U) (T:=T) (fun X hx => (hl X hx).2)
  by_cases hn : 16384*O.card ≤ T*U.card
  · left
    have hm : T*U.card ≤ 4*((∑ X ∈ U, X.card)-1280*(O.card+U.card)) := by
      have := Nat.mul_le_mul_right U.card ht
      omega
    by_cases he : U.card=0
    · simp [he]
    rw [pow_one]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero he) 8)
    have h₀ := Nat.pow_le_pow_left hm 9
    rw [mul_pow 4] at h₀
    have h₁ := h₀.trans (Nat.mul_le_mul_left (4^9) h)
    linarith only [h₁]
  right
  linarith only [Nat.mul_le_mul hq (le_of_not_ge hn),Nat.zero_le (O.card^2)]

theorem ordinary_input : Input 9 1 5 32768 :=
  ⟨by decide,by decide,by decide,by decide,ninth⟩

end Rich

end Views

end Directions
