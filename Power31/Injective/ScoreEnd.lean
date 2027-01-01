/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScoreSparse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

variable {ξ : ProbabilityMeasure Row.Speed} {M t : ℝ}

theorem AlongLimit.projection (h : F.AlongLimit π) (hl : BandLaw x L ξ)
    (u v : ℝ) (hu : |u| ≤ 6) (hv : v ∈ speeds x L) :
    (u,v) ∈ closure (Secants.base '' (π:Measure MacroPoint).support) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p,hp,hp',hp''⟩ := h.dense hl hu hv hε
  refine ⟨_,Set.mem_image_of_mem _ hp,?_⟩
  rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt hp' hp''

theorem AlongLimit.live (h : F.AlongLimit π) (hl : BandLaw x L ξ)
    (ht : |t| < 3/2) (M : ℝ) : Score.Live L M t π := by
  obtain ⟨v,hv,w,hw,_,_,hne,_⟩ := triple D
  have h₁ : ∃ v ∈ speeds x L, v ≠ M := by
    by_cases h : v = M
    · exact ⟨w,hw,h ▸ hne.symm⟩
    exact ⟨v,hv,h⟩
  obtain ⟨v,hv,hne⟩ := h₁
  have hb : |t*v| ≤ 6 := by
    rw [abs_mul]
    linarith only [mul_le_of_le_one_right (abs_nonneg t) (speed_bound hv),ht]
  have hc : Continuous (fun z : ℝ × ℝ => Score.cut (L*(z.1-t*Score.trim z.2))) :=
    Score.cut_cont.comp (continuous_const.mul
      (continuous_fst.sub (continuous_const.mul (Score.trim_cont.comp continuous_snd))))
  have hp : 0 < Score.cut (L*(t*v-t*Score.trim v)) := by
    rw [Score.trim_eq (speed_bound hv),sub_self,mul_zero]
    exact Score.cut_pos (by norm_num)
  have hu := continuousAt_const.eventually_lt (hc.continuousAt (x:=(t*v,v))) hp
  have hn := ((Score.trim_cont.comp continuous_snd).continuousAt (x:=(t*v,v))).eventually_ne
    (show Score.trim v ≠ M by rw [Score.trim_eq (speed_bound hv)]; exact hne)
  obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := ((mem_closure_iff_frequently.mp
    (h.projection hl _ _ hb hv)).and_eventually (hu.and hn)).exists
  exact ⟨p,hp,he⟩

theorem central_ne {P : MacroPoint} (hp : |P.1| ≤ 6) : P ≠ far := by
  intro he
  rw [he] at hp
  norm_num [far] at hp

theorem AlongLimit.impossible (h : F.AlongLimit π) (hl : BandLaw x L ξ)
    (hs : F.Sparse M) : False := by
  apply h.no_arc (G:=Score.root L M π)
  refine ⟨fun _ => speed_bound,speed_compact ..,?_,Measure.isClosed_support,
    ?_,h.projection hl,?_,?_⟩
  · intro v _
    obtain ⟨w,hw,z,hz,_,_,hne,_⟩ := triple D
    by_cases he : v = w
    · exact ⟨z,hz,he ▸ hne⟩
    exact ⟨w,hw,he⟩
  · intro p hp h₁
    exact ((h.supported hp).resolve_left (central_ne h₁)).1
  · intro t ht
    apply Score.root_cont
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const ht]
      with s hs
    exact h.live hl hs M
  intro p hp q hq h₁ h₂ hg ht
  exact (h.live hl ht M).root_eq
    (h.zero hs hp hq (central_ne h₁) (central_ne h₂) hg ht)

theorem finish (D : Kit x L) (hl : BandLaw x L ξ)
    (he : ∀ F : Packet D, ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (M : ℝ),
      (F.sub hφ.tendsto_atTop).Sparse M) : Rigidity x L := by
  by_contra hr
  obtain ⟨F⟩ := D.packet hr
  obtain ⟨φ,hφ,π,hπ⟩ := F.along_limit
  obtain ⟨ψ,hψ,M,hM⟩ := he (F.sub hφ.tendsto_atTop)
  exact (hπ.sub hψ.tendsto_atTop).impossible hl hM

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
