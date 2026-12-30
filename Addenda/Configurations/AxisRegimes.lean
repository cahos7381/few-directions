module

public import Addenda.Configurations.AxisNumeric
public import Addenda.Limits.Trace

/-!
# Two quadratic leading coefficients at the threshold of twice the size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

def lowBand (a f : ℕ) : Prop := a^2 ≤ 8*f + 20*a ∧ 8*f ≤ a^2 + 8*10^26*a

def highBand (a f : ℕ) : Prop := a^2 ≤ 4*f + 25*a ∧ 4*f ≤ a^2 + 1411200*a

theorem as_pair (p : Hidden.Pair O A u h) : Pair O A u (-u) :=
  ⟨p.gen,p.sub,fun _ hx => p.unit hx,p.plus,p.minus,fun h => p.nz (neg_eq_self.mp h.symm),
    p.off,by rw [norm_neg];exact p.off⟩

theorem out_pair (p : Hidden.Pair O A u h) : O \ A = {u,-u} := by
  rw [p.eq];exact figure_out (fun _ hx => p.unit hx) p.off

theorem budget (p : Hidden.Pair O A u h) (hm : (lines O).card ≤ 2*O.card) :
    2*(diameters A).card ≤ A.card ∧ A.card ≤ (both A).card ∧ (both A).card ≤ h ∧
    2*(diameters A).card + (both A).card = 2*A.card ∧
    h+(both A).card+(if code u ∈ roots h then 0 else 1) ≤ 2*A.card+20 := by
  have hs : Polar.shared h u A ⊆ Polar.hits h u := fun _ hx => Polar.without_axis p hx
  have hb := (card_le_card hs).trans (Polar.bound p.pos p.nz p.off)
  have hi := Polar.identity p
  have he := card_le_card (Trim.double p.pos p.even p.poly.sub)
  rw [card_roots p.pos] at he
  have hc := diam_count (as_pair p).zero
  rw [←imbalance_card,imbalance] at hc
  have hu : A.card ≤ (both A).card := card_le_card subset_union_left
  have := p.card
  exact ⟨by omega,hu,he,by omega,by omega⟩

theorem high (p : Hidden.Pair O A u h) (hm : (lines O).card ≤ 2*O.card)
    (ha : 7 ≤ A.card) (hp : code u ∈ roots h) : highBand A.card (count O 6) := by
  obtain ⟨hs,_,ht,hb,hi⟩ := budget p hm
  rw [ite_eq_left hp] at hi
  have q := as_pair p
  have hd := edge_defect p.pos p.even p.poly.sub hp
  exact Numeric.two hs (edge_cap q.zero _) (by omega) q.overlap_cap
    (q.linear_old ha p.pos p.even p.poly.sub hp) (q.decompose ha (out_pair p))

theorem low (p : Hidden.Pair O A u h) (hm : (lines O).card ≤ 2*O.card)
    (ha : 7 ≤ A.card) (hp : code u ∉ roots h) : lowBand A.card (count O 6) := by
  obtain ⟨hs,_,ht,hb,hi⟩ := budget p hm
  rw [ite_eq_right hp] at hi
  have q := as_pair p
  exact Numeric.one hs (by omega) (q.linear ha p.pos p.poly.sub)
    (q.new_axis ha (out_pair p) p.pos p.even p.poly.sub hp)

theorem regimes (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card) (hm : (lines O).card ≤ 2*O.card) :
    lowBand (O.card-2) (count O 6) ∨ highBand (O.card-2) (count O 6) := by
  obtain ⟨F,B,u,h,p⟩ := normalize he hg hs hq hA hn (by omega)
  have hB := p.card
  rw [card_image_of_injective _ F.injective] at hB
  have hf : (lines (O.image F)).card ≤ 2*(O.image F).card := by
    rwa [card_lines_affine,card_image_of_injective _ F.injective]
  rw [show O.card-2=B.card by omega,←count_affine (F := F)]
  by_cases hp : code u ∈ roots h
  · exact Or.inr (high p hf (by omega) hp)
  exact Or.inl (low p hf (by omega) hp)

end Trace

end Directions
