package hkmc2.utils

import hkmc2.semantics.*

class SymbolSubst:
  /** A replacement for a free reference to the receiver when specializing
    * a member body at a selection site. Local declarations keep their own receivers.
    */
  def receiverFor(owner: ThisSymbol): Option[Term] = None
  def mapBlockMemberSym(s: BlockMemberSymbol): BlockMemberSymbol = s
  def mapFlowSym(s: FlowSymbol): FlowSymbol = s
  def mapTempSym(s: TempSymbol): TempSymbol = s
  def mapVarSym(s: VarSymbol): VarSymbol = s
  def mapInstSym(s: InstSymbol): InstSymbol = s
  def mapBuiltInSym(s: BuiltinSymbol): BuiltinSymbol = s
  def mapTermSym(s: TermSymbol): TermSymbol = s
  def mapClassCtorSym(s: ClassCtorSymbol): ClassCtorSymbol = s
  def mapCtorSym(s: CtorSymbol): CtorSymbol = s
  def mapClsSym(s: ClassSymbol): ClassSymbol = s
  def mapModuleSym(s: ModuleOrObjectSymbol): ModuleOrObjectSymbol = s
  def mapTypeAliasSym(s: TypeAliasSymbol): TypeAliasSymbol = s
  def mapPatSym(s: PatternSymbol): PatternSymbol = s
  def mapTopLevelSym(s: TopLevelSymbol): TopLevelSymbol = s
  def mapErrorSym(s: ErrorSymbol): ErrorSymbol = s
  def mapLabelSym(s: LabelSymbol): LabelSymbol = s
  def mapSplitSym(s: SplitSymbol): SplitSymbol = s
  def mapInfVarSym(s: InfVarSymbol): InfVarSymbol = s

object SymbolSubst:
  object Id extends SymbolSubst

