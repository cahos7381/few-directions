/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.TableTies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

open Wiring

namespace Table

def charge (T : Table) (P : Finset ℂ) := toll T.N (T.label P) T.mult

variable {T : Table} {P : Finset ℂ} {C B : ℕ}

theorem On.positive (h : T.On P C) {i : ℕ} (hi : i ∈ range T.M) :
    1 ≤ T.charge P i := h.domX.toll_one _ hi

theorem On.bound (h : T.On P C) (hb : LineBound P B) (hB : B^2 ≤ T.small) :
    ∑ i ∈ range T.M, T.charge P i ≤ (10000*C+1:ℝ)*T.M := by
  have he : bar 0 T.M = range T.M := by ext; simp
  have hs : T.points.card ≤ 2*T.N := by
    refine (card_union_le T.X T.Y).trans ?_
    unfold N
    omega
  have hpow : T.points.card^2 ≤ 4*C*T.M := by
    have hh := Nat.mul_le_mul_left T.N h.patch.sizes
    change T.N*T.N ≤ T.N*(C*T.small) at hh
    rw [card_M]
    linarith only [hh,Nat.pow_le_pow_left hs 2]
  have hg : (∑ i ∈ bar 0 T.M, (gap (T.label P) i : ℝ)) ≤ (C:ℝ)*T.small := by
    have ho : T.label P T.M ≤ T.label P 0 + C*T.small :=
      h.patch.ordinal _ (T.left _) _ (T.right _) _ (T.left _) _ (T.right _)
    have hv : (∑ i ∈ bar 0 T.M, gap (T.label P) i) ≤ C*T.small := by
      rw [gap_sum h.labels,zero_add]
      omega
    exact_mod_cast hv
  have hl := h.log_sum hb hB
  rw [←he] at hl ⊢
  unfold charge
  rw [toll_eq]
  have hp : (T.points.card:ℝ)^2 ≤ 4*C*T.M := by exact_mod_cast hpow
  have hm : (T.M:ℝ) = T.N*(T.small:ℝ) := by exact_mod_cast T.card_M
  linarith only [hl,hp,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg T.N),
    congrArg (fun x : ℝ => C*x) hm,show (0:ℝ) ≤ C*T.M by positivity]

theorem On.atom (h : T.On P C) (hb : LineBound P B) (s : ℝ) :
    ((range T.M).filter fun i => T.f i = s).card ≤ B*T.N := by
  refine le_trans (card_le_mul_card_image_of_maps_to (f:=T.x)
    (fun i _ => T.left i) B ?_) (Nat.mul_le_mul_left _ (le_max_left ..))
  intro x _
  let F := ((range T.M).filter fun i => T.f i = s).filter fun i => T.x i = x
  rcases F.eq_empty_or_nonempty with he|⟨i,hi⟩
  · change F.card ≤ _
    simp [he]
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  have hc := h.clean.re_ne (h.incl (T.left_point i)) (h.incl (T.right_point i)) (T.neq i)
  have hu := (Rich.occupancy_link T.points hc).trans (Rich.link_size (hb.mono h.incl) ..)
  have hm := h.domX i hi
  change _ ≤ (Rich.occupancy T.points (T.x i) (T.y i) : ℝ) at hm
  refine le_trans (card_le_card ?_) ((Nat.cast_le.mp hm).trans hu)
  intro j hj
  obtain ⟨hj,hx'⟩ := mem_filter.mp hj
  obtain ⟨hj,hf'⟩ := mem_filter.mp hj
  have he := (h.truth j).symm.trans (hf'.trans (hf.symm.trans (h.truth i)))
  refine mem_filter.mpr ⟨hj,hx'.trans hx.symm,?_⟩
  rw [label,label,tick,tick,he]

end Table

end Directions.BandGap.Lift.Polar
