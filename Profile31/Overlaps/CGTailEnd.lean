/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailEstimate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! A uniform second-order obstruction for the combined exterior and
the three-point direction excess, valid already for finitely many
independent powers. -/

open Fibres Real

variable {A : Finset ℂ} {q : ℂ} {e : ℕ}

theorem strong (ha : 2 ≤ A.card) (hq : q≠0)
    (he : (joint A q).card ≤ e) (hf : FreeTo q (2*(A.card/e)+1)) :
    (A.card:ℝ)*(log (log A.card)-499) ≤ (e:ℝ)*log A.card := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  have he' : 0<e := lt_of_lt_of_le (joint_pos hA q) he
  obtain ⟨R,hr⟩ := representatives A
  obtain ⟨M,hm⟩ := has_peak hA R
  let p := (long A R M).card
  let n := A.card/e
  let w := (M*p)/(2*e)
  have hp : p≤e := hr.long_bound he _
  have hv : M*p ≤ A.card := hr.volume _
  have hp' : p≤A.card := le_trans (by simpa using Nat.mul_le_mul_right p hm.pos) hv
  have hn : n*e≤A.card := Nat.div_mul_le_self ..
  have hk : A.card < (n+1)*e := by rw [Nat.mul_comm];exact Nat.lt_mul_div_succ _ he'
  have hwp : 2*w*e≤M*p := by
    rw [show 2*w*e=w*(2*e) by ring]
    exact Nat.div_mul_le_self ..
  have hmw : M*p≤2*(w+1)*e := by
    rw [show 2*(w+1)*e=2*e*(w+1) by ring]
    exact (Nat.lt_mul_div_succ _ (by positivity : 0<2*e)).le
  have hw : w≤n := by
    exact (Nat.le_div_iff_mul_le he').mpr ((by nlinarith only [hwp,Nat.zero_le (w*e)] :
      w*e≤M*p).trans hv)
  apply estimate (n:=(n:ℝ)) (p:=(p:ℝ)) (w:=(w:ℝ)) (M:=(M:ℝ)) (D:=scale A R M)
      (by exact_mod_cast (show 1<A.card by omega)) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hn) (by exact_mod_cast hk.le) (by exact_mod_cast hw)
      (by exact_mod_cast hp) (by exact_mod_cast hp') (by positivity)
      (by exact_mod_cast hmw) rfl
  exact fun _ hs => raw hA hq hr he hk hw hwp hm hf hs

theorem joint_le_triangle (ha : 2≤A.card) (hq : q≠0) :
    (joint A q).card ≤ excess A (triangle q) := by
  have hh : (A ∪ joint A q).image some ⊆ (directions (scene A (triangle q))).erase none := by
    refine image_subset_iff.mpr fun x hx => ?_
    rcases mem_union.mp hx with hx|hx
    · simpa [label,act,chart] using transversal_mem (p:=(0,1)) (z:=(0,1))
        (T:=triangle q) (by simp) (by simp [triangle]) (by simp) hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
      simpa [label,act,chart] using transversal_mem (p:=(0,1)) (z:=(-1,1))
        (T:=triangle q) (by simp) (by simp [triangle]) (by simp) hy
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    simpa [label,act,chart,apex] using transversal_mem (p:=(0,1)) (z:=apex q)
      (T:=triangle q) (by simp) (by simp [triangle]) (by simp [apex,hq]) hy
  have hd : Disjoint A (joint A q) := by
    refine disjoint_left.mpr fun _ hx hy => ?_
    rcases mem_union.mp hy with hy|hy <;> exact (mem_sdiff.mp hy).2 hx
  have hi := card_le_card hh
  rw [card_image_of_injective _ (Option.some_injective _),card_union_of_disjoint hd,
    card_erase_of_mem (horizontal_mem _ ha)] at hi
  unfold excess
  omega

theorem triangle_lower_joint (ha : 2≤A.card) (hq : q≠0)
    (hf : FreeTo q (2*(A.card/excess A (triangle q))+1)) :
    (A.card:ℝ)*(log (log A.card)-499) ≤ (excess A (triangle q):ℝ)*log A.card :=
  strong ha hq (joint_le_triangle ha hq) hf

theorem triangle_lower_second (ha : 2≤A.card) (hs : Transcendental ℚ q) :
    (A.card:ℝ)*(log (log A.card)-499) ≤ (excess A (triangle q):ℝ)*log A.card :=
  triangle_lower_joint ha (fun h => hs (h.symm ▸ isAlgebraic_zero)) (of_transcendental hs _)

theorem joint_lower_second (ha : 2≤A.card) (hs : Transcendental ℚ q) :
    (A.card:ℝ)*(log (log A.card)-499) ≤ ((joint A q).card:ℝ)*log A.card :=
  strong (q:=q) ha (fun h => hs (h.symm ▸ isAlgebraic_zero)) le_rfl (of_transcendental hs _)

end Directions.Critical.ComplexGap.Tail
