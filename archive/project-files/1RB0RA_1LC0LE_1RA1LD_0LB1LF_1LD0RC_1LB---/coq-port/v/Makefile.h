VS := $(wildcard H112769_*.v)
all: $(VS:.v=.vo)
%.vo: %.v
	@echo "coqc $<"; coqc -Q . BusyCoq $<
deps.mk: $(VS)
	coqdep -Q . BusyCoq $(VS) > deps.mk 2>/dev/null
-include deps.mk
