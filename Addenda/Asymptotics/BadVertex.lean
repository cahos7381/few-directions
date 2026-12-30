module

public import Addenda.Asymptotics.BadBound

/-!
# Two steps of the normalized ratio argument for arbitrary new-axis vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

namespace Frame

variable {F : Frame}

theorem vertex (g : Ref h K p Y v) (hf : F.charts Y v)
    (q : Regular X p) (hr : X ⊆ roots h) (hx : x ∈ X) :
    (x/F.origin)^(2*K) ∈ F.cube 14 K := by
  have hu := products g.pos hr
  have h₀ : (marks X).card = 8 := by rw [mark_size,q.size]
  have hn : (marks X).card ≤ 7+1 := h₀.le
  have hc : cuts X Y (productOf X) v K :=
    fun _ hs hp ht => crossing g q hr hs hp (lt_of_lt_of_eq ht h₀)
  have hx' : (X.erase x).card = 3 := by rw [card_erase_of_mem hx,q.size]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hx'
  have ha : a ∈ X := erase_subset x X (by rw [he];simp)
  have hb : b ∈ X := erase_subset x X (by rw [he];simp)
  have ht : c ∈ X := erase_subset x X (by rw [he];simp)
  have h₁ := between (a := (b,true)) (b := (c,false)) g hf hr hu hc
    (mem_marks.mpr hb) (mem_marks.mpr ht) hn
  have h₂ := between (a := (a,true)) (b := (x,true)) g hf hr hu hc
    (mem_marks.mpr ha) (mem_marks.mpr hx) hn
  have h₃ := unit_ne (roots_unit g.pos (hr ha))
  have h₄ := unit_ne (roots_unit g.pos (hr hb))
  have h₅ := unit_ne (roots_unit g.pos (hr ht))
  have h₆ := F.nz
  have hw : productOf X = x*(a*(b*c)) := by
    rw [productOf,←mul_prod_erase _ _ hx,he]
    simp [hab,hac,hbc]
  have ht' := F.mul (m := 7) (n := 7) (k := K) h₁ h₂
  rw [←mul_pow] at ht'
  rw [pow_mul]
  convert ht' using 2
  simp only [site,gauge,mon,hw,Bool.false_eq_true,ite_true,ite_false]
  field_simp

theorem vertex_bound (g : Ref h K (code u) Y (productOf Y)) (q : Pair O A u (-u))
    (ha : 5 ≤ A.card) (he : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h)
    (hy : Y.card = 4) :
    (vertices A u).card ≤ h.gcd (2*K) * 29^3 := by
  obtain ⟨F,hf⟩ := exists_chart g.pos g.sub hy
  apply tally (F := F) (n := 14) (m := K) g.pos ((vertices_sub ..).trans hr)
  intro x hx
  obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hx
  exact vertex g hf (regular q ha hX g.pos he hr hp) ((mem_rem.mp hX).1.trans hr) hm

end Frame



def roof (h : ℕ) := h.gcd (2*200560490130) * 29^3

theorem refined (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (hh : 0 < h)
    (hv : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h) :
    (vertices A u).card ≤ roof h ∧
    (remainder A u).card ≤ (vertices A u).card * (cap 200560490130 4 * (2*cap 200560490130 4)) := by
  rcases (remainder A u).eq_empty_or_nonempty with e|⟨Y,hy⟩
  · simp [vertices,e]
  obtain ⟨hs,hc,_⟩ := mem_rem.mp hy
  have g : Ref h 200560490130 (code u) Y (productOf Y) :=
    ⟨hh,by decide,hs.trans hr,products hh (hs.trans hr),
      by rw [hc];exact full_cover,q.whole (by omega) hy,q.sum_ne (by omega) hy⟩
  exact ⟨Frame.vertex_bound g q (by omega) hv hr hp hc,by
    have ht := Atoms.restricted g q ha hr
    rwa [hc] at ht⟩

theorem roof_le (h : ℕ) : roof h ≤ 10^16 :=
  (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide : 0 < 2*200560490130)
    (Nat.gcd_dvd_right h _))).trans (by decide)

theorem improved (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (hh : 0 < h)
    (hv : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h) :
    (vertices A u).card ≤ 10^16 ∧ (remainder A u).card ≤ 10^42 := by
  obtain ⟨ht,hl⟩ := refined q ha hh hv hr hp
  have hk := ht.trans (roof_le h)
  exact ⟨hk,hl.trans ((Nat.mul_le_mul_right _ hk).trans (by decide))⟩

theorem narrow (hh : 40 < h) (hv : Even h) (hm : m ∈ Spectrum.variants h) :
    ∃ j, Even j ∧ j ≤ 10^42 ∧ m = Spectrum.floorCount h + j := by
  obtain ⟨p,a,hc,rfl⟩ := Spectrum.witness hh hv hm
  have ha : 7 ≤ (roots h).card := by rw [card_roots a.pos];omega
  refine ⟨_,?_,?_,Spectrum.full a⟩
  · rw [(Spectrum.excess a hc).1]
    exact Spectrum.paired_tests a.pos hv _
  rw [(Spectrum.excess a hc).1,←Triple.test_eq (as_pair a) (by omega) (Subset.refl _)]
  exact (improved (as_pair a) ha a.pos hv (Subset.refl _) hc).2

theorem apart (hh : 3*10^21 ≤ h) (hv : Even h) : Triple.value h ∉ Spectrum.variants h := by
  intro hm
  obtain ⟨r,_,he,hr⟩ := narrow (by omega) hv hm
  have ht := Triple.value_add h
  have hx := Numeric.choose (2*(h/4))
  have hs : 149*10^19*(2*(h/4)) ≤ (2*(h/4))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold Spectrum.floorCount at hr
  omega

end Tangencies

end Trace

end Directions
