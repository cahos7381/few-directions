/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankCut

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Ranks of translations and homotheties about a common center. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {G : Type*} [AddCommGroup G] {D : Finset G}
  {u : ℂ} {g : Chart}

def rankOf (D : Finset G) := (D.powerset.filter Independent).sup card

theorem maximal_frame (D : Finset G) : ∃ E : Finset G, Frame D E ∧ E.card=rankOf D := by
  let F := D.powerset.filter Independent
  have hf : F.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Independent]⟩⟩
  obtain ⟨E,hE,hmax⟩ := exists_max_image F card hf
  have hc : E.card = rankOf D :=
    le_antisymm (le_sup (f:=card) hE) (Finset.sup_le hmax)
  obtain ⟨hs,hi⟩ := mem_filter.mp hE
  rw [mem_powerset] at hs
  refine ⟨E,⟨hs,hi,?_⟩,hc⟩
  intro x hx
  by_cases ht : x∈E
  · exact multiple_mem ht
  apply multiple_of_dependent hi ht
  intro hu
  have hv := hmax (insert x E) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx hs),hu⟩)
  rw [card_insert_of_notMem ht] at hv
  omega

def HasOrder (S : Finset Chart) (d : ℕ) := 0<d ∧ Lower S d ∧ Upper S d

theorem model_order (M : Model S D) {x : G} (hx : x∈D)
    (h : ∀ m : ℕ, 0<m → m • x ≠ 0) : HasOrder S (rankOf D) := by
  obtain ⟨E,he,hc⟩ := maximal_frame D
  have hd := he.pos hx h
  rw [←hc]
  exact ⟨hd,lower M he hd,upper M he hd⟩

theorem additive_order {B : Finset ℂ} (M : Model S B) (hu : u∈B) (hn : u≠0) :
    HasOrder S (rankOf B) := by
  apply model_order M hu
  intro m hm
  rw [nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hn

def shifts (S : Finset Chart) := S.image Prod.snd

def shift_model (h : ∀ z∈S, z.1=1) : Model S (shifts S) where
  center := 0
  move t x := x+t
  zero := by funext x;simp
  add := by intro g t;funext x;simp only [Function.comp_apply];abel
  free x _ := fun _ _ he => add_left_cancel he
  cheap := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have he : act z = fun x => x+z.2 := by funext x;simp [act,h z hz]
    rw [←he]
    exact Available.of_mem hz
  labels := {0}
  draw _ t := t
  chart := ⟨0,mem_singleton_self _,Function.injective_id⟩
  cover := by
    intro z hz _ _
    exact ⟨0,mem_singleton_self _,_,mem_image_of_mem _ hz,fun t => by simp [act,h z hz]⟩

def scale (q : ℂ) : Additive ℂˣ :=
  Additive.ofMul (if h : q≠0 then Units.mk0 q h else 1)

def factor (t : Additive ℂˣ) : ℂ := (Additive.toMul t : ℂˣ)

theorem factor_scale (hu : u≠0) : factor (scale u) = u := by
  simp [scale,factor,hu]

theorem factor_add (s t : Additive ℂˣ) : factor (s+t) = factor s * factor t := by
  rw [factor,toMul_add,Units.val_mul]
  rfl

theorem factor_inj : Function.Injective factor :=
  fun _ _ h => Additive.toMul.injective (Units.ext h)

theorem factor_zero : factor 0 = 1 := rfl

theorem scale_infinite (hu : u≠0) (ht : Infinite u) (m : ℕ) (hm : 0<m) :
    m • scale u ≠ 0 := by
  intro he
  have hf := congrArg factor he
  rw [factor_zero,factor,toMul_nsmul,Units.val_pow_eq_pow_val] at hf
  change (factor (scale u))^m = 1 at hf
  exact ht m hm (by rwa [factor_scale hu] at hf)

def scales (S : Finset Chart) := S.image fun z => scale z.1

def CommonCenter (S : Finset Chart) (c : ℂ) := ∀ z∈S, act z c=c

theorem center_action {c : ℂ} (h : CommonCenter S c) (hg : g∈S) (x : ℂ) :
    act g x = c + g.1*(x-c) := by
  have he := h g hg
  unfold act at *
  linear_combination he

def scale_model {c : ℂ} (hr : ∀ z∈S,z.1≠0) (h : CommonCenter S c) :
    Model S (scales S) where
  center := c
  move t x := c + factor t * (x-c)
  zero := by funext x;simp [factor_zero]
  add := by intro g t;funext x;simp [factor_add,mul_assoc]
  free x hx := fun _ _ he =>
    factor_inj (mul_right_cancel₀ (sub_ne_zero.mpr hx) (add_left_cancel he))
  cheap := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hf : act z = fun x => c+factor (scale z.1)*(x-c) := by
      funext x
      rw [factor_scale (hr _ hz),center_action h hz]
    rw [←hf]
    exact Available.of_mem hz
  labels := {0}
  draw _ t := c + factor t
  chart := ⟨0,mem_singleton_self _,fun _ _ h => factor_inj (add_left_cancel h)⟩
  cover := by
    intro z hz _ _
    refine ⟨0,mem_singleton_self _,_,mem_image_of_mem _ hz,?_⟩
    intro t
    rw [center_action h hz,add_sub_cancel_left,factor_add,factor_scale (hr _ hz),mul_comm]

end Rank

end ComplexGap

end Directions.Critical
