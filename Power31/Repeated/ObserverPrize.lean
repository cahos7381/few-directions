/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverBeacon
public import Frontier.Windows.PacketPairs

/-!
# The packet alternative at a supported mixed crossing
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {P : ℕ → Finset ℂ} {Q V : Finset ℂ} {E : Finset (ℂ × ℂ)}
  {L a I b H K T C n : ℕ} {A : ℝ} {x y u z d : ℂ}

theorem prize_formula (x d : ℂ) (p r : ℕ) :
    Rich.combine (1-prize r p) (prize r p) (x,x-(p+1) • d) =
      x + (r+1) • d := by
  have h₁ : (p+1) • d = ((p:ℝ)+1) • d := by
    rw [←Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,Nat.cast_one]
  have h₂ : (r+1) • d = ((r:ℝ)+1) • d := by
    rw [←Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,Nat.cast_one]
  have h₃ : prize r p * ((p:ℝ)+1) = -((r:ℝ)+1) := by
    unfold prize
    exact div_mul_cancel₀ _ (by positivity)
  simp only [Rich.combine,h₁,h₂,sub_smul,one_smul,smul_sub,smul_smul,h₃,neg_smul]
  abel

theorem tick_combine (Q : Finset ℂ) {α : ℝ} (hα : α ≠ 0)
    (hh : Rich.combine (1-α) α (x,u) = z) : tick Q x z = tick Q x u := by
  have hz : z-x = α • (u-x) := by
    rw [←hh]
    simp only [Rich.combine,sub_smul,one_smul,smul_sub]
    abel
  rw [tick,tick,slope,slope,hz,code_smul _ hα]

theorem diff_ne (x : ℂ) (hd : d ≠ 0) (p : ℕ) : x ≠ x-(p+1) • d := by
  have h : ((p:ℝ)+1) • d ≠ 0 := smul_ne_zero (by positivity) hd
  rw [←Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,Nat.cast_one]
  exact fun hh => h (sub_eq_self.mp hh.symm)

theorem packet_prize (hc : Rich.Coupled E H K T C x y) (hH : H ≤ I) :
    ∃ u v : ℂ, (∃ w, (u,w) ∈ E) ∧ (∃ w, (v,w) ∈ E) ∧
      x ≠ u ∧ reach x v ≤ reach x u ∧
      ∃ r ≤ I, ∃ p ≤ I, Rich.combine (1-prize r p) (prize r p) (x,u) = v := by
  obtain ⟨d,hd,p,r,hp,hr,h₁,h₂,h₃⟩ := hc.neighbors
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rcases le_total (reach x (x+(r+1) • d)) (reach x (x-(p+1) • d)) with h|h
  · exact ⟨_,_,⟨_,h₂⟩,⟨_,h₃⟩,diff_ne x hd p,h,r,by omega,p,by omega,prize_formula x d p r⟩
  refine ⟨_,_,⟨_,h₃⟩,⟨_,h₂⟩,?_,h,p,by omega,r,by omega,?_⟩
  · simpa only [smul_neg,sub_neg_eq_add] using diff_ne x (neg_ne_zero.mpr hd) r
  simpa only [smul_neg,sub_neg_eq_add,←sub_eq_add_neg] using prize_formula x (-d) r p

def Checked (P : ℕ → Finset ℂ) (n a I b : ℕ) (x y u : ℂ) : Prop :=
  u ∈ P n ∧ (x ≠ u →
    b ≤ Angles.length (P n) (x,u) y ∧ Angles.length (P n) (x,u) y ≤ horizon P n ∧
    Mark (P n) a I 1 (x,y) u)

theorem packet_charge (hc : Rich.Coupled E H K T C x y) (hH : H ≤ I)
    (he : (x,y) ∈ (P n).offDiag) (hs : TwoSided (P n) A L (x,y))
    (hu : ∀ v w, (v,w) ∈ E → Checked P n a I b x y v) :
    (x,y) ∈ bundle P L a I b A n := by
  obtain ⟨u,v,⟨w,hw⟩,⟨z,hz⟩,hn,hr,r,hr',p,hp,hf⟩ := packet_prize hc hH
  obtain ⟨hb,hh,hm⟩ := (hu u w hw).2 hn
  apply bundle_mem hr' hp (le_refl _)
  exact mem_filter.mpr ⟨he,hs,u,(hu u w hw).1,hn,v,(hu v z hz).1,hf,
    fun _ => tick_combine _ (prize_neg r p).ne hf,hb,hh,hm,hr⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
