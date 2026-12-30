/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapLine
public import Directions.NearMinimum.DilationEnergy

/-!
# Bounded line multiplicity controls dilation energy and codegrees
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Dilations

namespace LineBound

variable {P S X : Finset ℂ} {s : ℂ → ℝ} {p q x y u v : ℂ}
    {n r c m N K B : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {G : Finset (ℝ × ℂ)}

theorem pair_budget (hp : LineBound P B) :
    ∑ f ∈ G, (source P f).offDiag.card ≤ B * P.card^3 := by
  let T := G.sigma fun f => (source P f).offDiag
  let g : (Σ _ : ℝ × ℂ, ℂ × ℂ) → ℂ × ℂ × ℂ := fun t =>
    (t.2.1,t.2.2,act t.1 t.2.1)
  let h : (Σ _ : ℝ × ℂ, ℂ × ℂ) → ℂ := fun t => act t.1 t.2.2
  have he : T.card = ∑ f ∈ G, (source P f).offDiag.card := card_sigma _ _
  rw [← he,show P.card^3=(P ×ˢ P ×ˢ P).card by simp [card_product];ring]
  apply card_le_mul_card_image_of_maps_to (f:=g)
  · intro t ht
    obtain ⟨_,ht⟩ := mem_sigma.mp ht
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp ht
    exact mem_product.mpr ⟨(mem_filter.mp ha).1,mem_product.mpr
      ⟨(mem_filter.mp hb).1,(mem_filter.mp ha).2⟩⟩
  rintro ⟨p,q,z⟩ _
  let U := T.filter fun t => g t = (p,q,z)
  have hi : Set.InjOn h (↑U : Set (Σ _ : ℝ × ℂ, ℂ × ℂ)) := by
    rintro ⟨f,x,y⟩ hf ⟨f',x',y'⟩ hf' he
    obtain ⟨ht,hg⟩ := mem_filter.mp hf
    obtain ⟨_,hg'⟩ := mem_filter.mp hf'
    simp only [g,Prod.mk.injEq] at hg hg'
    obtain ⟨rfl,rfl,hz⟩ := hg
    obtain ⟨rfl,rfl,hz'⟩ := hg'
    have hd : x' ≠ y' := (mem_offDiag.mp (mem_sigma.mp ht).2).2.2
    have hm := hz.trans hz'.symm
    change act f y' = act f' y' at he
    have h₂ : f.1=f'.1 := smul_left_injective ℝ (sub_ne_zero.mpr hd.symm)
      (by change f.1 • (y'-x') = f'.1 • (y'-x');rw [←diff f,←diff f',he,hm])
    have h₃ : f=f' := Prod.ext h₂ (add_left_cancel (show f.1 • x' + f.2=f.1 • x' + f'.2 by
      conv_rhs => rw [h₂]
      exact hm))
    rw [h₃]
  change U.card ≤ B
  rw [← card_image_of_injOn hi]
  apply hp.by_diff (p:=z) (v:=q-p)
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (mem_offDiag.mp (mem_sigma.mp (mem_filter.mp ht).1).2).2.1).2
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  have hg := (mem_filter.mp ht).2
  simp only [g,Prod.mk.injEq] at hg
  rw [← hg.1,← hg.2.1,← hg.2.2]
  exact ⟨_,diff t.1 t.2.1 t.2.2⟩

theorem excess_bound (hp : LineBound P B) :
    ∑ f ∈ G, (excess P f)^2 ≤ B * P.card^3 := by
  apply le_trans _ (pair_budget (G:=G) hp)
  apply sum_le_sum
  intro f _
  rw [offDiag_card,excess]
  generalize (source P f).card = n
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,show (n+1)*(n+1) = (n+1)*n+(n+1) by ring]
              rw [Nat.add_sub_cancel];nlinarith

theorem work_estimate (hp : LineBound P B) (hv : Valid s S) :
    (work P S s - S.card^2)^2 ≤ mult S s * (B * P.card^3) := by
  let D := S ×ˢ S
  let G := D.image (relative s)
  let z := freq D (relative s)
  have hz : ∀ i ∈ D, relative s i ∈ G := fun _ hi => mem_image_of_mem _ hi
  have hbound : work P S s ≤ S.card^2 + ∑ f ∈ G, z f * excess P f := by
    apply (work_map hv).trans
    have he : ∑ i ∈ D, excess P (relative s i) = ∑ f ∈ G, z f * excess P f := by
      rw [←sum_fiberwise_of_maps_to hz]
      apply sum_congr rfl
      intro f _
      rw [sum_congr rfl (fun _ hi => congrArg (excess P) (mem_filter.mp hi).2),
        sum_const,smul_eq_mul]
      have hh : (D.filter fun i => relative s i=f).card = z f := by
        unfold z freq
        congr 1
        ext i
        simp
      exact congrArg (· * excess P f) hh
    rw [←he,show S.card^2 = ∑ _ ∈ D, 1 by simp [D,sq],←sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold excess
    omega
  refine le_trans (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add'.mpr hbound) 2) ?_
  refine (sum_mul_sq_le_sq_mul_sq G z (excess P)).trans ?_
  exact Nat.mul_le_mul (freq_sq_sum hz).le (excess_bound hp)

section Graph

variable {ι τ κ : Type*}
    {D : Finset ι} {E : ι → Finset ι} {label : ι → τ} {key : ι → κ}

theorem graph_bound (hsub : ∀ x ∈ D, E x ⊆ D)
    (hl : ∀ x ∈ D, ∀ t, freq (E x) label t ≤ m)
    (hk : ∀ t, freq D key t ≤ K)
    (hc : ∀ x ∈ D, ∀ y ∈ E x, key x=key y)
    (hu : ∀ y ∈ D, ∀ z ∈ D, label y ≠ label z →
      (D.filter fun x => y ∈ E x ∧ z ∈ E x).card ≤ B) :
    (∑ x ∈ D, (E x).card)^2 ≤
      D.card*((∑ x ∈ D, (E x).card)*m + D.card*(K*B)) := by
  have ht := sum_mul_sq_le_sq_mul_sq D (fun _ => 1) (fun x => (E x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at ht
  apply ht.trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum (count_forks hsub hl))
  rw [sum_add_distrib,←sum_mul,sum_comm]
  apply Nat.add_le_add_left
  apply sum_le_card_nsmul
  intro y hy
  rw [sum_comm]
  have he (z) (hz : z ∈ D) : (∑ x ∈ D, if forks E label x y z then 1 else 0)
      ≤ if key z=key y then B else 0 := by
    rw [←card_as_sum]
    split_ifs with hh
    · by_cases h : label y = label z
      · simp [forks,h]
      exact le_trans (card_le_card fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩) (hu y hy z hz h)
    have ha : D.filter (fun x => forks E label x y z) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hy,hz,_⟩ := mem_filter.mp hx
      exact hh ((hc _ hx _ hz).symm.trans (hc _ hx _ hy))
    rw [ha,card_empty]
  apply le_trans (sum_le_sum he)
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hk _)

end Graph

theorem pencil_bound (hp : LineBound X B) {t : ℝ} (ht : t ≠ 0)
    (hs : ∀ x ∈ X, t • x = u+s x • v) : X.card ≤ B := by
  apply hp.by_diff (Subset.refl _) (p:=t⁻¹ • u) (v:=v)
  intro x hx
  refine ⟨s x/t,?_⟩
  apply smul_right_injective ℂ ht
  change t • (x-t⁻¹ • u) = t • ((s x/t) • v)
  rw [smul_sub,hs x hx,smul_smul,mul_inv_cancel₀ ht,one_smul,smul_smul,mul_div_cancel₀ _ ht]
  abel

theorem codegree (hp : LineBound S B) (hv : Valid s S) (hn : s j.2 ≠ s l.2) :
    ((S ×ˢ S).filter fun i => j ∈ links S s i ∧ l ∈ links S s i).card ≤ B := by
  let A := (S ×ˢ S).filter fun i => j ∈ links S s i ∧ l ∈ links S s i
  have hx : A.image Prod.fst ⊆ S := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp hi).1).1
  have ht : Set.InjOn Prod.fst (↑A : Set (ℂ × ℂ)) := by
    intro i hi k hk he
    obtain ⟨hi,hj,_⟩ := mem_filter.mp hi
    obtain ⟨hk,hl,_⟩ := mem_filter.mp hk
    change i.1=k.1 at he
    have hh := (relation hv hk hl).2
    rw [←he,(relation hv hi hj).2] at hh
    exact Prod.ext he (sub_right_inj.mp (smul_right_injective ℂ (hv _ (mem_product.mp hi).1) hh))
  change A.card ≤ B
  rw [←card_image_of_injOn ht]
  apply pencil_bound (s:=s) (hp.mono hx) (u:=s j.2 • j.1-s l.2 • l.1)
    (v:=j.2-l.2) (sub_ne_zero.mpr hn)
  intro x h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hj,hl⟩ := mem_filter.mp hi
  exact pencil hv hi hj hl

end LineBound

end Directions.BandGap.Lift


