import Submission.Chain.GuardsCore
import Submission.Chain.GuardsLayout

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Project the residual ample vectors to a dense bipartite socket relation.
An absent complement contributes a one-element dummy coordinate, of scale 1. -/
namespace SC.Guards
open Finset TreeCount
open scoped Classical
noncomputable section

def Flank.key (F : Flank) (g : Lab) := if F.on then g F.sock else 0
def Flank.pool (F : Flank) (H : Host) (g : Lab) := if F.on then H.nb (g F.par) else {0}
def Flank.scale (F : Flank) (d : ℕ) := if F.on then d else 1
lemma Flank.scale_pos (F : Flank) {d : ℕ} (hd : 0<d) : 0<F.scale d := by simp only [scale]; split <;> omega
lemma Flank.pool_bound (F : Flank) {H : Host} {K d} (hK : 0<K) (hD : ∀ x, (H.nb x).card≤K*d) (g : Lab) :
    (F.pool H g).card ≤ K*F.scale d := by
  by_cases a : F.on=true <;> simp [pool,scale,a,hD]
  omega

private lemma scale_product {T Q L R} (lay : Layout T Q L R) (d : ℕ) :
    L.scale d * R.scale d = d^(Q.roots.card-(tips Q L R).card) := by
  have sub (F : Flank) (law : F.Law Q) : F.cut ⊆ Q.roots := by
    intro x hx; obtain ⟨a,rfl⟩ := Flank.mem_cut.mp hx; exact law.boundary a
  have h := card_sdiff_add_card_eq_card (union_subset (sub L lay.left) (sub R lay.right))
  change (tips Q L R).card + (L.cut ∪ R.cut).card = Q.roots.card at h
  rw [← h,Nat.add_sub_cancel_left]
  by_cases hl : L.on=true <;> by_cases hr : R.on=true <;> simp [Flank.cut,Flank.scale,hl,hr,lay.sockets,pow_two]

/-- The labels of all ordinary tips are now fixed, and are already known when
the two complementary guides are requested. Each retained pair certifies an
actual ample tuple, not just two independent marginal choices. -/
structure Sockets (Q : Form) (L R : Flank) (H : Host) (o : Bool) (M d C : ℕ) (g : Lab) where
  E : Finset (ℕ×ℕ)
  sub : E ⊆ L.pool H g ×ˢ R.pool H g
  mass : L.scale d * R.scale d ≤ C*E.card
  realize : ∀ x y, (x,y)∈E → ∃ f, Ample Q H o M f ∧ L.key f=x ∧ R.key f=y ∧
    ∀ z∈tips Q L R, f z=g z

theorem dense_sockets {T Q L R H o M K n d C} (lay : Layout T Q L R) (ht : Q.Tree)
    (leaf : ∀ x∈Q.roots, ∃ y∈Q.inner, ∀ z, Q.Join x z ↔ z=y) (ne : Q.inner.Nonempty)
    (hn : 0<n) (hd : 0<d) (hv : H.verts.card≤n) (hD : ∀ x, (H.nb x).card≤K*d)
    {F : Finset Lab} (fam : F ⊆ amps Q H o M) (mass : n*d^Q.edges.card≤C*F.card) :
    ∃ g∈F, Nonempty (Sockets Q L R H o M d (C*K^(Q.inner.card-1)*K^(tips Q L R).card) g) := by
  have rows' : F⊆rows Q H o := fam.trans (filter_subset ..)
  obtain ⟨core,_,A,subA,fixed,amass⟩ := dense_core ht leaf ne hn hd hv hD rows' mass
  let Z := tips Q L R
  obtain ⟨g,hg,B,subB,zt,bmass⟩ := freeze_tips ht.1.1 (fun x hx ↦ by
    obtain ⟨p,hp,all⟩ := leaf x hx; exact ⟨p,hp,(all p).mpr rfl⟩) hd hD (subA.trans rows') fixed amass (tips:=Z) sdiff_subset
  have coreEq {f} (hf : f∈B) (x) (hx : x∈Q.inner) := (fixed f (subB hf) x hx).trans (fixed g hg x hx).symm
  let key (f : Lab) := (L.key f,R.key f)
  have coord {D : Flank} (law : D.Law Q) {f} (hf : f∈B) : D.key f∈D.pool H g := by
    by_cases on : D.on=true
    · have fit := row_fits (rows' (subA (subB hf))); have e := fits_join fit (law.adj on)
      rw [coreEq hf D.par (law.parent on)] at e
      simp only [Flank.key,Flank.pool,on,if_true]; exact mem_filter.mpr ⟨(fit.2.1 _ (ht.1.1 (law.boundary on))).1,e⟩
    · simp [Flank.key,Flank.pool,on]
  have inj : Set.InjOn key ↑B := by
    intro f hf u hu e; funext x
    by_cases hx : x∈Q.verts
    · by_cases hr : x∈Q.roots
      · by_cases hl : x∈L.cut
        · obtain ⟨on,rfl⟩ := Flank.mem_cut.mp hl; simpa [key,Flank.key,on] using congrArg Prod.fst e
        by_cases hb : x∈R.cut
        · obtain ⟨on,rfl⟩ := Flank.mem_cut.mp hb; simpa [key,Flank.key,on] using congrArg Prod.snd e
        have hz : x∈Z := mem_sdiff.mpr ⟨hr,fun h ↦ (mem_union.mp h).elim hl hb⟩
        exact (zt f hf _ hz).trans (zt u hu _ hz).symm
      exact (coreEq hf x (mem_sdiff.mpr ⟨hx,hr⟩)).trans (coreEq hu x (mem_sdiff.mpr ⟨hx,hr⟩)).symm
    exact (row_off (rows' (subA (subB hf))) hx).trans (row_off (rows' (subA (subB hu))) hx).symm
  refine ⟨g,subA hg,⟨B.image key,?_,?_,?_⟩⟩
  · intro e he; obtain ⟨f,hf,rfl⟩ := mem_image.mp he; exact mem_product.mpr ⟨coord lay.left hf,coord lay.right hf⟩
  · rw [scale_product lay,card_image_of_injOn inj]; exact bmass
  · intro x y h; obtain ⟨f,hf,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_filter.mp (fam (subA (subB hf)))).2,congrArg Prod.fst eq,congrArg Prod.snd eq,zt f hf⟩

/-- A dense relation contains a dense left set all of whose continuations are
dense. The constants are independent of the scales of either pool. -/
theorem dense_columns {K C dx dy : ℕ} {X Y : Finset ℕ} {E : Finset (ℕ×ℕ)}
    (hy : 0<dy) (hX : X.card≤K*dx) (hY : Y.card≤K*dy) (sub : E⊆X ×ˢ Y)
    (mass : dx*dy≤C*E.card) : let c := 2*(K+1)*C
    let N := fun x : ℕ ↦ Y.filter fun y ↦ (x,y)∈E
    let S := X.filter fun x ↦ dy≤c*(N x).card
    dx ≤ (c*K)*S.card := by
  intro c N S
  have split : E.card = ∑ x ∈ X, (N x).card := by
    rw [card_eq_sum_card_fiberwise (s:=E) (f:=Prod.fst) (t:=X) (fun e he ↦ (mem_product.mp (sub he)).1)]
    apply sum_congr rfl; intro x hx
    apply card_bij (fun e _ ↦ e.2)
    · intro e he; obtain ⟨h,eq⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨(mem_product.mp (sub h)).2,eq ▸ h⟩
    · intro e he a ha eq; exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm) eq
    · intro y hy; exact ⟨(x,y),mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩,rfl⟩
  have hsum : c*E.card ≤ X.card*dy + S.card*(c*(K*dy)) := by
    rw [split,mul_sum]
    calc _ ≤ ∑ x ∈ X, (dy + if dy≤c*(N x).card then c*(K*dy) else 0) := by
           apply sum_le_sum; intro x _; split_ifs with h
           · exact (Nat.mul_le_mul_left c ((card_filter_le ..).trans hY)).trans (Nat.le_add_left ..)
           · omega
         _ = _ := by simp [sum_add_distrib,← sum_filter,S]
  have upper := hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_right dy hX) _)
  have low := Nat.mul_le_mul_left (2*(K+1)) mass
  apply Nat.le_of_mul_le_mul_right (c:=dy) _ hy
  dsimp only [c] at *; nlinarith only [upper,low,Nat.zero_le (K*dx*dy),Nat.zero_le (dx*dy)]

end
end SC.Guards
