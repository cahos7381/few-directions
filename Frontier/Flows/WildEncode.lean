/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildTranslation

/-!
# Encoding rank flows and reading finite trajectories at a total limit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
namespace Paths

variable {Ω K : Type*}

def trajectory (P : Flow Ω) (ω : Ω) : Record :=
  fun w j k => decide (P.rank (P.root ω w.1 w.2) j 0 = k)

theorem trajectory_hit (P : Flow Ω) (ω : Ω) (w : Tail.Window) (j k : ℤ) :
    hit (trajectory P ω) w j k ↔ P.rank (P.root ω w.1 w.2) j 0 = k :=
  decide_eq_true_iff

theorem trajectory_valid (P : Flow Ω) (ω : Ω) : Valid (trajectory P ω) := by
  simp only [Valid,Consistent,Total,trajectory_hit]
  refine ⟨⟨fun _ => P.initial _ _, fun _ _ _ _ h h' => h.symm.trans h', ?_⟩,
    fun _ _ => ⟨_,rfl⟩⟩
  rintro ⟨a,b⟩ t k j l hk hl
  change P.rank (P.root ω a b) t 0 = k at hk
  change P.rank (P.root ω (a+t) (b+k)) j 0 = l at hl
  let x := P.root ω a b
  have he := P.rank_follow x t j
  change P.rank (P.root (P.root ω a b) t (P.rank (P.root ω a b) t 0)) j 0 =
    P.rank (P.root ω a b) (t+j) 0 - P.rank (P.root ω a b) t 0 at he
  rw [P.root_root,hk,hl] at he
  change P.rank (P.root ω a b) (t+j) 0 = k+l
  omega

theorem trajectory_disp (P : Flow Ω) (ω : Ω) (w : Tail.Window) (j : ℤ) :
    disp (trajectory P ω) w j = P.rank (P.root ω w.1 w.2) j 0 :=
  (disp_iff (trajectory_valid P ω) _ _ _).mpr ((trajectory_hit ..).mpr rfl)

def encode (P : Flow Ω) (mark : Ω → K) (ω : Ω) : World K :=
  (trajectory P ω, fun w => mark (P.root ω w.1 w.2))

theorem rank_encode (P : Flow Ω) (mark : Ω → K) (ω : Ω) (j i : ℤ) :
    (flow K).rank (encode P mark ω) j i = P.rank ω j i := by
  change i + disp (trajectory P ω) (0,i) j = _
  rw [trajectory_disp]
  change i + P.rank (P.root ω 0 i) j 0 = _
  rw [Flow.root, P.time.zero, P.spatial, zero_add, add_sub_cancel]

theorem encode_root (P : Flow Ω) (mark : Ω → K) (ω : Ω) (t k : ℤ) :
    encode P mark (P.root ω t k) = shift (t,k) (encode P mark ω) := by
  apply Prod.ext
  · funext w j l
    simp only [encode,trajectory,shift,translate,Prod.fst_add,Prod.snd_add,P.root_root]
  · funext w
    exact congrArg mark (P.root_root ω t k w.1 w.2)


theorem read_rank [TopologicalSpace K] {X : Type*} {d : Filter X}
    {x : World K} {s : X → World K} (hs : Tendsto s d (𝓝 x))
    (hx : Valid x.1) (hv : ∀ n, Valid (s n).1) (j i : ℤ) :
    ∀ᶠ n in d, (flow K).rank (s n) j i = (flow K).rank x j i := by
  have h := ((continuous_bit (0,i) j (disp x.1 (0,i) j)).comp continuous_fst).tendsto x
  have he := h.comp hs
  rw [nhds_discrete,tendsto_pure] at he
  filter_upwards [he] with n hn
  change i + disp (s n).1 (0,i) j = i + disp x.1 (0,i) j
  exact congrArg (i+·) ((disp_iff (hv n) _ _ _).mpr (hn.trans (spec hx _ _)))

end Paths

end Directions.BandGap.Lift.Rank.Wild
