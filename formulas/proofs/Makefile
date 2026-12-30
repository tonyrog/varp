# the proof-log examples: write every log and check it
CHECKS = drup lrat veripb veripb_mix veripb_weighted interpolate

check: $(CHECKS)

$(CHECKS):
	@echo "=== $@"; sh $@/check.sh

clean:
	rm -rf $(addsuffix /out,$(CHECKS))

.PHONY: check clean $(CHECKS)
