module

public import Lift30.Background.Rigidity.Escape28Resolution
public import Directions.Conic.LoomPartners

/-!
# Lifting monochromatic mates to physical time

The scale and the coloring can vary with the configuration. There is no
minimum angular spacing assumption. The size of the physical time window
is independent of the point count.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e : ℂ × ℂ}
    {α : Type*} {B L K T D q k : ℕ} {x : ℂ} {μ : ℝ}

def Adjacent (P : Finset ℂ) (k T : ℕ) (μ : ℝ)
    (c : ℂ → α) (d : ℝ) (x : ℂ) :=
  ∃ A ⊆ P, x ∈ A ∧ (∀ b, k ≤ (wing A x b).card) ∧ (∀ y ∈ A, c y = c x) ∧
    ∀ y ∈ A, ∀ z ∈ A, y ≠ z → |μ*(slope y z-d)| ≤ T

def Company (P : Finset ℂ) (k T : ℕ) (μ : ℝ)
    (c : ℂ → α) (e : ℂ × ℂ) :=
  Adjacent P k T μ c (angle e) e.1 ∧ Adjacent P k T μ c (angle e) e.2

theorem center_adjacent {c : ℂ → α} {A : Finset ℂ} (hL : 0 < L)
    (hc : Calm (slopeSet P) K L μ (angle e))
    (ha : Centered P (groupOf P L e*L) ((groupOf P L e+1)*L) k c x A) :
    Adjacent P k (K*L) μ c (angle e) x := by
  refine ⟨A,ha.sub,ha.mem,ha.many,ha.mono,fun y hy z hz h => ?_⟩
  have he : Wiring.Edge P (tick P y z) y z := ⟨ha.sub hy,ha.sub hz,h,rfl⟩
  have hv := ha.clique y hy z hz h
  have hu : groupOf P L e*L ≤ tick P e.1 e.2 := Nat.div_mul_le_self _ _
  have hw : tick P e.1 e.2 < (groupOf P L e+1)*L := by
    exact (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at hv hw
  rw [Nat.cast_mul]
  apply hc _ le_rfl _ he.mem
  · change tick P y z ≤ tick P e.1 e.2 + L
    omega
  change tick P e.1 e.2 ≤ tick P y z + L
  omega

theorem quiet_subfamily (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    (hb : 0 < B) (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ))
    (hv : ∀ e ∈ E, |angle e| ≤ B) (hn : 16*q*(2*L+1) ≤ P.card) :
    ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧
      ∀ e ∈ A, Calm (slopeSet P) (speed B q) L μ (angle e) := by
  rcases E.eq_empty_or_nonempty with h|h
  · exact ⟨E,Subset.rfl,Nat.le_add_right ..,by simp [h]⟩
  let r (e : ℂ × ℂ) := tick P e.1 e.2
  obtain ⟨w,hw,hmin⟩ := E.exists_min_image r h
  obtain ⟨v,hv',hmax⟩ := E.exists_max_image r h
  have hg (e) (h : e ∈ E) : angle e ∈ slopeSet P := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (he h)
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    exact slope_mem hx hy h₂
  have hu (e) (h : e ∈ E) : |dir (slopeSet P) (r e)| ≤ B := by
    change |dir (slopeSet P) (rank (slopeSet P) (angle e))| ≤ B
    rw [dir_rank (hg e h)]
    exact hv e h
  exact isolate_calm (M:=L) (q:=q) (a:=r w) (b:=r v) hp he
    (fun e h => ⟨hmin e h,hmax e h⟩) hb hm hμ (hmin v hv') (rank_lt (hg v hv'))
    (abs_le.mp (hu w hw)).1 (abs_le.mp (hu v hv')).2 hn

theorem physical_mates (α : Type*) [Fintype α] (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q)
    (k : ℕ) :
    ∃ T N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) → ∀ c : ℂ → α,
      ∀ E ⊆ Sectors.pairs P, (∀ e ∈ E, |angle e| ≤ B ∧ ¬ Company P k T μ c e) →
        q*E.card < P.card^2 := by
  obtain ⟨L,N,hl,h⟩ := partners α hd (show 0 < 2*q by positivity) k
  refine ⟨speed B q*L,N+16*q*(2*L+1),fun P hp hn hm he μ hμ hμ' c E hs hv => ?_⟩
  obtain ⟨A,ha,ha',hc⟩ := quiet_subfamily (L:=L) (q:=q) hp hs hb hμ hμ'
    (fun e h => (hv e h).1) (by omega)
  let c' := fun (_ : ℕ) => c
  have hh := h P hp (by omega) hm he c'
  have hu : A ⊆ lonely P L k c' := by
    intro e ht
    refine mem_filter.mpr ⟨hs (ha ht),?_⟩
    rintro ⟨U,V,h₁,h₂,_⟩
    exact (hv e (ha ht)).2 ⟨center_adjacent hl (hc e ht) h₁,center_adjacent hl (hc e ht) h₂⟩
  linarith only [ha',hh,Nat.mul_le_mul_left (2*q) (card_le_card hu),Nat.zero_le (P.card^2)]

end Directions.BandGap.Escape28.Clock
