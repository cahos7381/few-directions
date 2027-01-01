/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJBoundary

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

theorem admissible_nonzero (hm : 0<m) (hc : 3≤U.card+m)
    (hp : ∀ u∈U,u≠0) (hI : ∃ u∈U,Infinite u) :
    Admissible (Examples.template U m) := by
  refine ⟨?_,?_,Examples.triangle hm hc hI⟩
  · intro z hz
    rcases mem_union.mp hz with h'|h'
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
      exact inv_ne_zero (hp _ hu)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    exact one_ne_zero
  obtain ⟨u,hu,hi⟩ := hI
  obtain ⟨z,hz,he⟩ := Examples.realizes hu m
  exact ⟨_,Examples.mem_row U hm,z,hz,he.symm ▸ hi⟩

theorem realize_list (hd : 1≤d) (hm : 3≤m) (hhm : L.card≤m)
    (h₁ : 1∈L) (hq : ∀ i,q i∈L) (ha : Coordinates L q f B) (hN : 0<N)
    (hg : Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial))) :
    ∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=L.card ∧
      Admissible T ∧ Free.limitAt T d (f.totient*N) ∧
      ((∀ u∈L,u.im=0) → RealTemplate T) ∧
      ((∀ u∈L,0<u.re) → ∀ w∈T,0<w.2.re) := by
  let i : Fin d := ⟨0,hd⟩
  let U := L.erase 1
  let s := m-U.card
  let T := Examples.template U s
  have hu : U.card=L.card-1 := card_erase_of_mem h₁
  have hi := trans_infinite (ha.independent.transcendental i)
  have hqi : q i∈U := mem_erase.mpr ⟨hi.ne_one,hq i⟩
  have hs : 0<s := by unfold s; omega
  have he : U.card+s=m := by unfold s; omega
  have hc : T.card=m := (Examples.card U s).trans he
  have ht : Admissible T := admissible_nonzero hs (by omega)
    (fun _ hx => ha.nonzero _ (mem_of_mem_erase hx)) ⟨_,hqi,hi⟩
  let p := Examples.row 0
  let z := Examples.foot (q i)
  have hb : Base T p z := ⟨ht.external,Examples.mem_row U hs,Examples.mem_foot hqi s,
    fun hx => hi.ne_one (inv_eq_one.mp hx.symm)⟩
  have hL : ratios T p=L := by
    unfold T p
    rw [row_ratios U hs,insert_erase h₁]
  refine ⟨T,hc,(ratio_card (ht.external _ hb.first) T).symm.trans (congrArg card hL),ht,?_,
    fun hr => Examples.real (fun _ hx => hr _ (mem_of_mem_erase hx)) s,
    fun hp => Examples.pos (fun _ hx => hp _ (mem_of_mem_erase hx)) s⟩
  have hx := Strip.not_flat ht
  have hl := calibrated hb hx (hL.symm ▸ ha : Coordinates (ratios T p) q f B)
    hd (by positivity : (0:ℝ)<N/d.factorial) hg (div_mul_cancel₀ _ (by positivity))
  have hz : rank T p z=1 := row_rank hb hx
  rwa [hz,one_mul] at hl

theorem phases (hd : 1≤d) (hh : d+2≤h) (hhm : h≤m)
    (hf : 0<f) (hN : 0<N) (hu : h≤f*(d+N)) :
    ∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧
      Admissible T ∧ Free.limitAt T d (f.totient*N) ∧
      (f≤2 → RealTemplate T) ∧ (f=1 → ∀ w∈T,0<w.2.re) := by
  have hs : Volume.Sizes d f N h := ⟨hf,hN,by omega,hu,by omega⟩
  obtain ⟨s,hp⟩ := Volume.sizes_iff.mp hs
  obtain ⟨q,hi,hR,hP⟩ := Examples.independent d
  obtain ⟨B,L,_,h₁,hq,hc,_,hL,hg⟩ := Volume.phase_attain hd hi hp
  obtain ⟨T,hm,ht,ha,hl,hr,hpos⟩ := realize_list hd (by omega) (hL.le.trans hhm) h₁ hq hc hN hg
  exact ⟨T,hm,ht.trans hL,ha,hl,fun h₂ =>
    hr ((Volume.signed_iff hc).mpr ⟨hR,by omega⟩),fun h₁' =>
    hpos ((Volume.positive_iff hc).mpr ⟨hR,hP,h₁'⟩).2⟩

end Toric.Joint

end ComplexGap


end Directions.Critical
