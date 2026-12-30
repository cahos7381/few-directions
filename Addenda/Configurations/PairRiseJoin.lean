module

public import Addenda.Configurations.PairRiseBridge

/-!
# Two arcs separated by a short gap have one consecutive band of labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


theorem short_band (g : ℂ) (hp : l+2≤p) (hq : l+2≤q) :
    bands g (g^(p+l)) p q=Shapes.tile g g (2*(p+q+l)-3) := by
  ext x
  rw [bands,mem_union,mem_union,mem_first,mem_innerRun,mem_tile,mem_tile]
  constructor
  · rintro ((⟨i,hi,hl,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,hl,rfl⟩)
    · exact ⟨i-1,by omega,by rw [←pow_succ',show i-1+1=i by omega]⟩
    · exact ⟨p+l+i-1,by omega,by rw [←pow_succ',←pow_add,show p+l+i-1+1=p+l+i by omega]⟩
    exact ⟨p+l+(p+l)+i-1,by omega,by
      rw [←pow_succ',sq,←pow_add,←pow_add,show p+l+(p+l)+i-1+1=p+l+(p+l)+i by omega]⟩
  rintro ⟨i,hi,rfl⟩
  rw [←pow_succ']
  by_cases h : i+1≤2*p-3
  · exact .inl (.inl ⟨i+1,by omega,h,rfl⟩)
  by_cases h' : i+1<p+l+(p+q-1)
  · exact .inl (.inr ⟨i+1-(p+l),by omega,by rw [←pow_add,show p+l+(i+1-(p+l))=i+1 by omega]⟩)
  exact .inr ⟨i+1-(p+l+(p+l)),by omega,by omega,by
    rw [sq,←pow_add,←pow_add,show p+l+(p+l)+(i+1-(p+l+(p+l)))=i+1 by omega]⟩

theorem gap_apart (hd : Distinct g N) (hg : g≠0) (hl : p+q+l≤N) :
    apart g (g^(p+l)) p q := by
  intro i hi j hj he
  rw [←pow_add] at he
  have := hd.inj hg (by omega) (by omega) he
  omega

theorem gap_in (hp : 0<N) (hg : IsPrimitiveRoot g N) (l p q : ℕ) :
    twinSet g (g^l) p q ⊆ roots N := by
  intro x hx
  rcases mem_twinSet.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact power_root hp hg.pow_eq_one _
  rw [←pow_add]
  exact power_root hp hg.pow_eq_one _

theorem capped_size (hp : 0<N) (hg : IsPrimitiveRoot g N) (k : ℕ) :
    (Shapes.tile g g k).card=min k N := by
  have hz := hg.ne_zero hp.ne'
  have hd := large_step hg le_rfl
  by_cases hk : k≤N
  · rw [min_eq_left hk]
    exact tile_size hd hz hz hk
  rw [min_eq_right (by omega : N≤k)]
  have h₁ : Shapes.tile g g k⊆roots N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
    rw [←pow_succ']
    exact power_root hp hg.pow_eq_one _
  have h₂ : Shapes.tile g g N⊆Shapes.tile g g k := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
    exact mem_tile.mpr ⟨i,by omega,rfl⟩
  exact le_antisymm ((card_le_card h₁).trans_eq (card_roots hp))
    ((tile_size hd hz hz le_rfl).symm.trans_le (card_le_card h₂))

theorem gap_build (hn : 5≤n) (hl : l+2≤n/2) (hN : n+l≤N) :
    Realized n (min (2*(n+l)-3) N) 2 N := by
  let p := (n+1)/2
  let q := n/2
  have h : p+q=n := by unfold p q;omega
  have hq : q=n/2 := rfl
  have hp : 0<N := by omega
  have hg := base_prim hp
  have hz := hg.ne_zero hp.ne'
  apply h ▸ center_realized (N:=N) (p:=p) (q:=q) (c:=Margin.base N^(p+l))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (pow_ne_zero _ hz) (gap_apart (large_step hg le_rfl) hz (by omega)) (gap_in hp hg _ _ _)
  rw [short_band _ (by omega) (by omega),capped_size hp hg,h]

theorem odd_build (hn : 5≤n) (hl : 2*n≤m+3) (hu : m+7≤2*n+2*(n/2))
    (he : Odd m) (hN : m≤N) : Realized n m 2 N := by
  obtain ⟨a,ha⟩ := he
  have h := gap_build (N:=N) (l:=a+2-n) hn (by omega) (by omega)
  rwa [show min (2*(n+(a+2-n))-3) N=m by omega] at h

theorem fill_build (hn : 5≤n) (hl : 2*n≤m+3) (hu : m+7≤2*n+2*(n/2)) :
    Realized n m 2 m := by
  have h := gap_build (N:=m) (l:=n/2-2) hn (by omega) (by omega)
  rwa [show min (2*(n+(n/2-2))-3) m=m by omega] at h

end Turn.Rise

end Directions
