/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightSpan

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! Exact realization of any positive transverse rank for a prescribed
list of positive real algebraically independent relative heights,
with arbitrary positive multiplicities. -/

open Heights

theorem realize_profile {d s r : ℕ} (hd : 0<d) {q : Fin d → ℂ}
    (hq : Positive q) (m : Option (Fin d) → ℕ) (hm : ∀ l, 0<m l)
    (hs : ∑ l, m l=s+1) (hr : 0<r) (hr' : r<s) :
    ∃ (T : Finset Point) (p z : Point),
      T.card=s+1 ∧ (T.image Prod.snd).card=d+1 ∧ RealModel.RealTemplate T ∧
      (∀ w∈T, 0<w.2.re) ∧ Full T p z q ∧ ¬Fibres.Flat T ∧ rank T p z q=r ∧
      p=(0,1) ∧ T.image Prod.snd=univ.image (ordinate q) ∧
      ∀ l, (T.filter fun x => x.2=ordinate q l).card=m l := by
  obtain ⟨P,hP⟩ := config (n:=s-1) hd hq m hm (by omega) hr (by omega)
  exact ⟨P.template,Config.first,P.second,P.card.trans (by omega),P.heights_card,P.real,P.pos,
    P.full,P.nonflat hr,P.rank_eq,rfl,P.heights_eq,fun l => (P.count l).trans (hP l)⟩

theorem realize_heights {d s r : ℕ} (hd : 0<d) (hs : d≤s) (hr : 0<r) (hr' : r<s) :
    ∃ (T : Finset Point) (p z : Point) (q : Fin d → ℂ),
      T.card=s+1 ∧ (T.image Prod.snd).card=d+1 ∧ RealModel.RealTemplate T ∧
      (∀ w∈T, 0<w.2.re) ∧ Full T p z q ∧ ¬Fibres.Flat T ∧ rank T p z q=r := by
  obtain ⟨q,hq,hq₀,hq₁⟩ := Examples.independent d
  let m : Option (Fin d) → ℕ := fun l => if l=none then s-d+1 else 1
  have hm (l) : 0<m l := by unfold m;split <;> omega
  have hc : ∑ l, m l=s+1 := by
    rw [Fintype.sum_option]
    simp [m]
    omega
  obtain ⟨T,p,z,ht,ht',hR,hp,hf,hn,he,_⟩ := realize_profile hd
    (show Positive q from ⟨hq,hq₀,hq₁⟩) m hm hc hr hr'
  exact ⟨T,p,z,q,ht,ht',hR,hp,hf,hn,he⟩

end Directions.Critical.ComplexGap.Levels.Free
