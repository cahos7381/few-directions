/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedFresh

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

variable {w : Window} {f : Image} {t : ℝ} {r : List ℕ} {i j a b : ℕ}
  {p q : V} {x y z : ℂ}

def rung (p : V) : V := ⟨-p.x,0,p.d⟩
def fixedRung (p : V) : V := ⟨-p.x,0,p.d-p.y⟩
def advance (p q : V) : V := ⟨p.y*q.x-p.x*q.d,0,p.d*q.d⟩

theorem rung_at (hp : p.At t x) (hz : z.im=0) (he : z.re = -x.re) :
    (rung p).At t z := by
  obtain ⟨d,hd,hn,hx,_⟩ := hp
  refine ⟨_,hd,hn,?_,?_⟩
  · rw [he,mul_neg]; exact hx.neg
  rw [hz,mul_zero]; exact Poly.at0 _

theorem advance_at (hp : p.At t x) (hq : q.At t y) (hz : z.im=0)
    (he : z.re = -x.re + x.im*y.re) : (advance p q).At t z := by
  obtain ⟨d,hd,hn,hx,hy⟩ := hp
  obtain ⟨e,hg,hn',hx',_⟩ := hq
  refine ⟨_,hd.mul hg,mul_ne_zero hn hn',?_,?_⟩
  · rw [he, show d*e*(-x.re + x.im*y.re) = d*x.im*(e*y.re) - d*x.re*e by ring]
    exact (hy.mul hx').sub (hx.mul hg)
  rw [hz,mul_zero]; exact Poly.at0 _

theorem fixed_at (hp : p.At t x) (hz : z.im=0) (hn : x.im ≠ 1)
    (he : z.re = -x.re/(1-x.im)) : (fixedRung p).At t z := by
  obtain ⟨d,hd,hn',hx,hy⟩ := hp
  have hh := sub_ne_zero.mpr hn.symm
  have h : d-d*x.im = d*(1-x.im) := by ring
  refine ⟨_,hd.sub hy,h.symm ▸ mul_ne_zero hn' hh,?_,?_⟩
  · rw [he,h,show d*(1-x.im)*(-x.re/(1-x.im)) = -(d*x.re) by field_simp]
    exact hx.neg
  rw [hz,mul_zero]; exact Poly.at0 _

def largePoints (r : List ℕ) (f : Image) : List V :=
  rung (f 2 0) :: fixedRung (f 2 0) ::
  (List.range (n r 0)).map (fun c => advance (f 2 0) (f 0 c))

theorem Frame.large (F : Frame w t r f) (hl : 3 ≤ r.length)
    (H : MixedFacts (bump r 0) w false) :
    ∃ u ∈ largePoints r f, u.At t (w 0 (n r 0)) := by
  have hn := last_n (r:=r) (Nat.zero_le _)
  have h := H.long_init (by rw [length_bump];split <;> omega)
    (by rw [n_bump (Nat.zero_le _),ite_eq_right (by decide : (1:ℕ) ≠ 0),F.second])
    _ F.first hn
  have hp := F.fit 2 hl 0 (F.facts.pos 2 hl)
  have hz := H.horizontal _ hn
  rcases h with h|⟨c,hc,h⟩|⟨h',h⟩
  · exact ⟨_,List.mem_cons_self,rung_at hp hz h⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr hc,rfl⟩)),advance_at hp (F.fit 0 (by omega) c hc) hz h⟩
  exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,fixed_at hp hz h' h⟩

end Mixed

end Cert

end Directions.Critical
