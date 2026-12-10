import Submission.Proof.FiberSweepAll

/-! Simultaneous collision classes. Match the ranks before and after separately in
each geometric fiber. The resulting permutation only moves names *inside* intact
incoming subwords, including when many distinct multiple collisions are simultaneous. -/
namespace Research104.WindowMovie
noncomputable section
open Finset List FiberSweep FiberSweep.Polar
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {A Z : Type*} [Fintype A]

/-- A permutation inside one fixed key fiber. The rank is computed only in that
fiber; unrelated strands may have identical horizontal readings. -/
theorem match_ranks (key : A → Z) (u v : A → ℝ)
    (ui : ∀ i j, key i=key j → u i=u j → i=j) (vi : ∀ i j, key i=key j → v i=v j → i=j) :
    ∃ σ : Equiv.Perm A, (∀ i, key (σ i)=key i) ∧ ∀ i j, key i=key j → (v (σ i)<v (σ j) ↔ u i<u j) := by
  let F (z : Z) := {i : A // key i=z}
  let rank (w : A → ℝ) (hw : ∀ i j, key i=key j → w i=w j → i=j) (z : Z) :=
    let S := (univ : Finset (F z)).image (fun i ↦ w i.val)
    let E : F z ≃ S := Equiv.ofBijective (fun i ↦ ⟨_,mem_image_of_mem _ (mem_univ i)⟩)
      ⟨fun i j e ↦ Subtype.ext (hw i.val j.val (i.property.trans j.property.symm) (congrArg Subtype.val e)),
       fun y ↦ by obtain ⟨i,_,e⟩ := mem_image.mp y.property; exact ⟨i,Subtype.ext e⟩⟩
    let eq : S.card=Fintype.card (F z) := (Fintype.card_coe S).symm.trans (Fintype.card_congr E).symm
    E.trans (S.orderIsoOfFin eq).symm.toEquiv
  have cmp (w hw z) (a b : F z) : rank w hw z a < rank w hw z b ↔ w a.val < w b.val := by
    let S := (univ : Finset (F z)).image (fun i ↦ w i.val)
    let pt (i : F z) : S := ⟨w i.val,mem_image_of_mem _ (mem_univ i)⟩
    let iso := S.orderIsoOfFin (k := Fintype.card (F z)) (by
      dsimp only [S]; rw [card_image_of_injective,card_univ]; exact fun a b e ↦ Subtype.ext (hw _ _ (a.property.trans b.property.symm) e))
    exact iso.symm.lt_iff_lt (x := pt a) (y := pt b)
  let equiv (z) := (rank u ui z).trans (rank v vi z).symm
  let E := Equiv.sigmaFiberEquiv key
  let σ := (E.symm.trans (Equiv.sigmaCongrRight equiv)).trans E
  have acts (z : Z) (i : F z) : σ i.val=(equiv z i).val := by obtain ⟨i,rfl⟩ := i; rfl
  refine ⟨σ,fun i ↦ (acts _ ⟨i,rfl⟩) ▸ (equiv _ (⟨i,rfl⟩ : F (key i))).property,?_⟩
  intro i j eq; let a : F (key j) := ⟨i,eq⟩; let b : F (key j) := ⟨j,rfl⟩
  change v (σ a.val)<v (σ b.val) ↔ u a.val<u b.val
  rw [acts,acts,←cmp v vi,←cmp u ui]; simp [equiv]

/-- Simultaneous disjoint substitutions in a word. Only nontrivial fibers cost
anything. Intermediate states preserve the old movie, never its relabeling. -/
theorem compile_fibers (key : A → Z) (σ : Equiv.Perm A) (ks : ∀ i,key (σ i)=key i)
    (w : List A) (nd : w.Nodup) (_full : ∀ i, i ∈ w)
    (block : ∀ i, ∃ row : List A, row <:+: w ∧ ∀ j, j∈row ↔ key j=key i)
    {p : ℝ} (hp : 0≤p) (m : Movie A w) :
    ∃ out : Movie A (w.map σ), m.states ⊆ out.states ∧ out.budget p ≤ m.budget p +
      ∑ z ∈ univ.image key, (((univ.filter fun j ↦ key j=z).card.choose 2 : ℕ):ℝ)*(3*p) := by
  let fiber (z : Z) := univ.filter (fun j ↦ key j=z)
  let permOn (S : Finset Z) (i : A) := if key i∈S then σ i else i
  have keyP (S i) : key (permOn S i)=key i := by dsimp [permOn]; split <;> simp [ks]
  have injP (S) : Function.Injective (permOn S) := by
    intro i j h; have eq := (keyP S i).symm.trans ((congrArg key h).trans (keyP S j))
    by_cases a : key j∈S <;> simpa only [permOn,eq,a,if_true,if_false,Equiv.apply_eq_iff_eq] using h
  have go (S : Finset Z) (sub : S ⊆ univ.image key) : ∃ out : Movie A (w.map (permOn S)), m.states ⊆ out.states ∧
      out.budget p ≤ m.budget p + ∑ z ∈ S, (((fiber z).card.choose 2:ℕ):ℝ)*(3*p) := by
    induction S using Finset.induction_on with
    | empty => rw [show w.map (permOn ∅)=w from (List.map_congr_left (g := id) fun i _ ↦ by simp [permOn]).trans (List.map_id w)]; simpa using (show ∃ out : Movie A w, m.states ⊆ out.states ∧ out.budget p ≤ m.budget p from ⟨m,Subset.rfl,le_rfl⟩)
    | insert z S nz ih =>
      obtain ⟨old,st,bd⟩ := ih ((Finset.subset_insert ..).trans sub)
      obtain ⟨i,_,hz⟩ := mem_image.mp (sub (mem_insert_self z S))
      obtain ⟨row,⟨a,b,eq⟩,mem⟩ := block i
      have mr (j) : j∈row ↔ key j=z := (mem j).trans (by rw [hz])
      have n : (a++row++b).Nodup := eq ▸ nd
      have nr : row.Nodup := (List.nodup_append'.mp (List.nodup_append'.mp n).1).2.1
      have outa (j) (hj : j∈a) : key j≠z := fun h ↦ (List.nodup_append'.mp (List.nodup_append'.mp n).1).2.2 hj ((mr _).mpr h)
      have outb (j) (hj : j∈b) : key j≠z := fun h ↦ (List.nodup_append'.mp n).2.2 (List.mem_append_right a ((mr _).mpr h)) hj
      have pe : row.Perm (row.map σ) := by
        apply List.perm_of_nodup_nodup_toFinset_eq nr (nr.map σ.injective)
        ext j; simp only [List.mem_toFinset,List.mem_map,mr]
        exact ⟨fun h ↦ ⟨σ.symm j,by simpa only [←ks (σ.symm j),Equiv.apply_symm_apply] using h,σ.apply_symm_apply j⟩,fun ⟨k,h,e⟩ ↦ e ▸ (ks k).trans h⟩
      let l := a.map (permOn S); let r := b.map (permOn S)
      have l₀ : w.map (permOn S)=l++(row++r) := by
        rw [←eq,List.map_append,List.map_append,List.append_assoc]; congr 2
        exact (List.map_congr_left fun j hj ↦ by simp [permOn,(mr _).mp hj,nz]).trans (List.map_id' row)
      have outside (u : List A) (ok : ∀ j∈u,key j≠z) : u.map (permOn (insert z S))=u.map (permOn S) :=
        List.map_congr_left fun j hj ↦ by simp [permOn,ok _ hj]
      have l₁ : w.map (permOn (insert z S))=l++(row.map σ++r) := by
        rw [←eq,List.map_append,List.map_append,outside a outa,outside b outb,List.append_assoc]; congr 2
        exact List.map_congr_left fun j hj ↦ by simp [permOn,(mr _).mp hj]
      have dr : (row++r).Nodup := (List.nodup_append'.mp (l₀ ▸ nd.map (injP S))).2.1
      have castM {u v : List A} (eq : u=v) (o : Movie A u) : ∃ h : Movie A v, h.states=o.states ∧ h.budget p=o.budget p := by subst v; exact ⟨o,rfl,rfl⟩
      obtain ⟨mid,sm,bm⟩ := castM l₀ old
      obtain ⟨more,ss,bb⟩ := collision_script p hp l row _ r pe dr mid
      obtain ⟨out,so,bo⟩ := castM l₁.symm more
      have count : row.length=(fiber z).card := by
        rw [←List.toFinset_card_of_nodup nr]; congr 1; ext j; simp [fiber,mr]
      refine ⟨out,so ▸ st.trans (sm ▸ ss),?_⟩
      rw [bo] ; rw [bm,List.length_map,count] at bb; rw [sum_insert nz]; linarith
  obtain ⟨out,ok,h⟩ := go _ Subset.rfl
  have eq : permOn (univ.image key)=σ := by funext j; simp [permOn]
  exact eq ▸ ⟨out,ok,h⟩
end
end Research104.WindowMovie
