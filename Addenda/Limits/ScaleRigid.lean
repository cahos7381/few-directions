module

public import Addenda.Limits.ScaleDeform

/-!
# Rigidity of all scalar lifts preserving parallel edge ratios
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

variable [Fintype ι]

theorem sample.endpoint (h : sample x y) (hz : obeys x y z) (a b : ℂ)
    (he : spans univ (perturb x z a 0) (perturb y z b 0)) :
    separate univ (perturb x z a 0) (perturb y z b 0) := by
  have hp := stays_proper h.1 z a b
  apply Tight.full_limit he (perturb_follows x z a univ) (perturb_follows y z b univ) hp
  apply Eventually.frequently
  filter_upwards [hp] with n hn
  obtain ⟨hx,hy⟩ := coordinates_obey x y
  have hm := ((hx.perturb hz a (shrink n)).preserves (hy.perturb hz b (shrink n))
    h.1.sep).card hn.sep
  have hs := h.2.2
  unfold short at hs
  omega

theorem sample.zero (h : sample x y) (hz : obeys x y z)
    (hn : wedge x y o i j ≠ 0) (ho : z o=0) (hi : z i=0) (hj : z j=0) :
    ∀ k, z k=0 := by
  intro k
  by_contra hk
  let a := (x o-x k)/z k
  let b := (y o-y k)/z k
  have he : wedge (perturb x z a 0) (perturb y z b 0) o i j = wedge x y o i j := by
    simp [wedge,perturb,ho,hi,hj]
  have hs := h.endpoint hz a b ⟨o,mem_univ _,i,mem_univ _,j,mem_univ _,he ▸ hn⟩
  have hx : perturb x z a 0 k = perturb x z a 0 o := by
    simp [perturb,ho,a,div_mul_cancel₀ _ hk]
  have hy : perturb y z b 0 k = perturb y z b 0 o := by
    simp [perturb,ho,b,div_mul_cancel₀ _ hk]
  exact hk ((congrArg z (hs k (mem_univ _) o (mem_univ _) hx hy)).trans ho)

theorem sample.agree (h : sample x y) (hu : obeys x y u) (hv : obeys x y v)
    (hn : wedge x y o i j ≠ 0) (ho : u o=v o) (hi : u i=v i) (hj : u j=v j) :
    u=v := by
  let z (k : ι) := u k-v k
  have hz : obeys x y z := by
    intro a b c d hn t ht
    unfold z
    linear_combination hu a b c d hn t ht - hv a b c d hn t ht
  exact funext fun k => sub_eq_zero.mp
    (h.zero hz hn (sub_eq_zero.mpr ho) (sub_eq_zero.mpr hi) (sub_eq_zero.mpr hj) k)

theorem sample.lift_of_anchor (h : sample x y) (ha : anchored x y o i j)
    (hz : obeys x y z) :
    z = linear x y (z i-z o) (z j-z o) (z o) := by
  have hn := ha.area.trans_ne one_ne_zero
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
  obtain ⟨hx,hy⟩ := coordinates_obey x y
  exact h.agree hz (hx.linear hy _ _ _) hn (by simp [linear,h₁,h₂])
    (by simp [linear,h₃,h₄]) (by simp [linear,h₅,h₆])

theorem sample.lift (h : sample x y) (hz : obeys x y z) :
    ∃ a b c, z = linear x y a b c := by
  obtain ⟨o,_,i,_,j,_,hn⟩ := h.2.1
  obtain ⟨a,b,c,d,p,q,_,he,hf⟩ := coordinates hn
  have ha := cram hn
  rw [he,hf] at ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
  unfold linear at h₁ h₂ h₃ h₄ h₅ h₆
  let r := z i-z o
  let s := z j-z o
  obtain ⟨hx,hy⟩ := coordinates_obey x y
  have hu := (hx.linear hy a b p).linear (hx.linear hy c d q) r s (z o)
  have hv := h.agree hz hu hn (by simp [linear,h₁,h₂])
    (by simp [linear,h₃,h₄,r]) (by simp [linear,h₅,h₆,s])
  refine ⟨r*a+s*c,r*b+s*d,r*p+s*q+z o,hv.trans ?_⟩
  funext k
  unfold linear
  ring

end Scale

end Directions
