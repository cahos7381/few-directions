module

public import Lift30.Background.Rigidity.Escape28Resolution

/-!
# An edge with a microscopic companion must lie in a crowded slope window
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {x y : ℂ} {B C J q L K D : ℕ} {a : ℝ}

theorem short.shadow (hs : short P C x) (hb : 0 < B) (hP : Bounded P B)
    (hx : x ∈ P) (hy : 1/(B:ℝ) ≤ |y.re-x.re|) (hn : 2*B*C ≤ P.card)
    (hu : Calm (slopeSet P) J L P.card (slope x y))
    (ha : (drift B C:ℝ)+J*(L:ℝ) ≤ a)
    (hk : (region (slopeSet P) P.card a (slope x y)).card ≤ K) :
    Shadow P L K (mate P C) x y := by
  refine ⟨hs.near.1,hs.near.2.1.symm,fun z hz hg ht => ?_⟩
  obtain ⟨hne,hv⟩ := hs.near.drift_bound hb hP hx hz (hy.trans hg) hn
  refine ⟨hne,region_rank ?_ hk⟩
  have hxz : Wiring.Edge P (tick P x z) x z :=
    ⟨hx,hz,ne_of_apply_ne _ (real_span hb (hy.trans hg)).symm,rfl⟩
  have hc := hu L le_rfl _ hxz.mem ht.1 ht.2
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P.card)] at hc
  have hh := mul_le_mul_of_nonneg_left
    (abs_sub_le (slope (mate P C x) z) (slope x z) (slope x y)) (Nat.cast_nonneg (α:=ℝ) P.card)
  rw [mul_add] at hh
  exact (hh.trans (add_le_add hv hc)).trans ha

def Tagged (P : Finset ℂ) (B C K : ℕ) (a : ℝ) (e : ℂ × ℂ) :=
  1/(B:ℝ) ≤ e.2.re-e.1.re ∧ (short P C e.1 ∨ short P C e.2) ∧
    (region (slopeSet P) P.card a (angle e)).card ≤ K

theorem spare_radius (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) (C : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : ℕ, ∃ N : ℕ, ∀ P : Finset ℂ,
      Wiring.Regular P → Bounded P B → N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ E ⊆ Sectors.pairs P, (∀ e ∈ E, Tagged P B C K a e) → q*E.card < P.card^2 := by
  let R := 2*B^2
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨L,hL,h⟩ := shadow_sparse hd (show 0 < 2*q by positivity)
  let a := (drift B C:ℝ)+speed R q*(L:ℝ)
  have ha : 0 < a := by unfold a speed; positivity
  refine ⟨a,ha,fun K => ?_⟩
  obtain ⟨N,hN⟩ := h K
  let N' := N+2*B*C+16*q*(2*L+1)+1
  refine ⟨N',fun P hp hP hn hm hc E hs he => ?_⟩
  have hn' : 0 < P.card := by unfold N' at hn; omega
  have hn₀ : (0:ℝ) < P.card := by exact_mod_cast hn'
  have hμ : (P.card:ℝ) ≤ R*(P.card:ℝ) := le_mul_of_one_le_left hn₀.le (by exact_mod_cast hr)
  by_contra! hg
  have he' : E.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun hh => by
    rw [hh,mul_zero] at hg
    exact (pow_pos hn' 2).not_ge hg)
  let r (e : ℂ × ℂ) := tick P e.1 e.2
  obtain ⟨w,hw,hmin⟩ := E.exists_min_image r he'
  obtain ⟨v,hv,hmax⟩ := E.exists_max_image r he'
  have hed (e) (h : e ∈ E) : Wiring.Edge P (r e) e.1 e.2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hs h)
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    exact ⟨hx,hy,ne_of_apply_ne _ h₂.ne,rfl⟩
  have hl (e) (h : e ∈ E) : 1/(B:ℝ) ≤ |e.2.re-e.1.re| := (he e h).1.trans (le_abs_self _)
  have hu₀ (e) (h : e ∈ E) : |dir (slopeSet P) (r e)| ≤ R := by
    change |dir (slopeSet P) (rank (slopeSet P) (slope e.1 e.2))| ≤ R
    rw [dir_rank (hed e h).mem]
    have hm' := mem_product.mp (mem_filter.mp (hs h)).1
    unfold R
    push_cast
    exact slope_size hb hP hm'.1 hm'.2 (hl e h)
  obtain ⟨V,hV,hg',hf⟩ := isolate_calm (M:=L) (q:=q) (a:=r w) (b:=r v) hp hs
    (fun e h => ⟨hmin e h,hmax e h⟩) hr hn₀ hμ (hmin v hv) (rank_lt (hed v hv).mem)
    (abs_le.mp (hu₀ w hw)).1 (abs_le.mp (hu₀ v hv)).2 (by unfold N' at hn; omega)
  have hj := hN P hp (by unfold N' at hn; omega) hm hc (mate P C) V (hV.trans hs)
  have hh : 2*q*V.card < P.card^2 := by
    apply hj
    intro e hv'
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (hs (hV hv'))).1
    obtain ⟨_,ht,hk⟩ := he e (hV hv')
    have hm' := hf e hv'
    have hy' := hl e (hV hv')
    have hr' : 2*B*C ≤ P.card := by unfold N' at hn; omega
    rcases ht with ht|ht
    · exact Or.inl (ht.shadow hb hP hx hy' hr' hm' le_rfl hk)
    unfold angle at hm' hk
    rw [slope_symm] at hm' hk
    rw [abs_sub_comm] at hy'
    exact Or.inr (ht.shadow hb hP hy hy' hr' hm' le_rfl hk)
  linarith only [hg,hg',hh,Nat.zero_le (P.card^2)]

end Directions.BandGap.Escape28.Clock
