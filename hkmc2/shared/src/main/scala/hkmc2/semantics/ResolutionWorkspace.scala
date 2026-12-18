package hkmc2
package semantics

import scala.collection.mutable
import hkmc2.utils.*, shorthands.*
import Term.*


object ResolutionWorkspace:
  /** A forward type can delay several uses in the same graph and activation.
    * Share one retry per unresolved dependency until the summary is available.
    * These subscriptions never propagate inference to an importer.
    */
  final class PendingDependencies(origin: ResolutionContext):
    private val listeners = mutable.ArrayBuffer.empty[ShapeListener[Set[VarSymbol]]]
    private val watched = mutable.Set.empty[TypeResolution]
    private val detach = mutable.ArrayBuffer.empty[() => Unit]
    private var completed = false
    def listen(listener: ShapeListener[Set[VarSymbol]]): Unit = listeners += listener
    def watch(dependency: TypeResolution)(retry: => Unit): Unit =
      if !completed && watched.add(dependency) then
        val cancel = dependency.inferenceHost(using origin).observe(_ => retry)(using origin)
        // Immediate replay can complete the search before observe returns.
        if completed then cancel() else detach += cancel
    def isPending: Bool = !completed
    def cancel(): Unit =
      completed = true
      detach.foreach(_())
      detach.clear()
      watched.clear()
      listeners.clear()
    def complete(binders: Set[VarSymbol]): Unit =
      val callbacks = listeners.toList
      cancel()
      callbacks.foreach[Unit](listener => listener(binders)(using origin))
