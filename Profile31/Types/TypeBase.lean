/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Types.TypeLaurent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! Choose a transcendence basis among the ratios from one anchor.
An active template has at least one nontorsion ratio. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

structure Data (T : Finset Point) (p : Point) (q : Fin d → ℂ) : Prop where
  anchor : p∈T
  independent : AlgebraicIndependent ℚ q
  realized : ∀ i, ∃ z∈T, p.2/z.2=q i
  spanning : ∀ z∈T, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) (p.2/z.2)

def Pure (T : Finset Point) (p : Point) (q : Fin d → ℂ) :=
  ∀ z∈T, Tied q (p.2/z.2)

theorem choose (hp : p∈T) : ∃ d : ℕ, ∃ q : Fin d → ℂ, Data T p q := by
  obtain ⟨d,q,hq,hr,ha⟩ := Graded.basis (T.image fun z => p.2/z.2)
  exact ⟨d,q,hp,hq,fun i => mem_image.mp (hr i),
    fun z hz => ha _ (mem_image_of_mem (fun z => p.2/z.2) hz)⟩

theorem Data.member (h : Data T p q) (i : Fin d) : q i ∈ heightGroup T := by
  obtain ⟨z,hz,he⟩ := h.realized i
  rw [←he]
  exact ratio_mem_heightGroup h.anchor hz

theorem Data.nonzero (h : Data T p q) (ht : Admissible T) (i : Fin d) : q i ≠ 0 :=
  MixedRank.nonzero ht.external (h.member i)

theorem Data.pos (h : Data T p q) (ht : Admissible T) (hs : Pure T p q) : 1≤d := by
  apply Nat.pos_of_ne_zero
  intro hd
  subst d
  have hh (z : Point) (hz : z∈T) : ∃ n : ℕ, 0<n ∧ (p.2/z.2)^n=1 := by
    obtain ⟨n,hn,b,hb⟩ := hs _ hz
    exact ⟨n,hn,by simpa using hb⟩
  obtain ⟨u,hu,v,hv,hi⟩ := ht.ratio
  obtain ⟨m,hm,h₁⟩ := hh _ hu
  obtain ⟨n,hn,h₂⟩ := hh _ hv
  have hp := ht.external _ h.anchor
  have heu := ht.external _ hu
  have hev := ht.external _ hv
  apply hi (m*n) (by positivity)
  rw [show u.2/v.2 = (p.2/v.2)/(p.2/u.2) by field_simp,div_pow,
    pow_mul (p.2/u.2),h₁,Nat.mul_comm,pow_mul,h₂,one_pow,one_pow,div_one]

theorem Data.laurent (h : Data T p q) (ht : Admissible T) (hs : Pure T p q) :
    ∃ g : Fin d → ℂ, (∀ i, g i≠0) ∧ ∀ z∈T, Laurent g (p.2/z.2) := by
  let V := T.image fun z => p.2/z.2
  have hv (x : ℂ) (hx : x∈V) : Tied q x := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hs _ hz
  obtain ⟨g,hg,hv⟩ := generators (h.nonzero ht) hv
  exact ⟨g,hg,fun z hz => hv _ (mem_image_of_mem (fun z => p.2/z.2) hz)⟩

end GrowthTypes

end ComplexGap

end Directions.Critical
