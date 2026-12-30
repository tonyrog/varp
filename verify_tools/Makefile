ROOT_DIR := $(dir $(realpath $(lastword $(MAKEFILE_LIST))))

all:
	(cd VeriPB; make)
	(cd drat-trim; make)
	(cd cake_lpr; make)

clone:
	git clone https://gitlab.com/MIAOresearch/software/VeriPB
	git clone https://github.com/marijnheule/drat-trim
	git clone https://github.com/tanyongkiam/cake_lpr

update:
	(cd VeriPB; git pull)
	(cd drat-trim; git pull)
	(cd cake_lpr; git pull)

install:
	ln -s $(ROOT_DIR)cake_lpr/cake_lpr ~/bin/cake_lpr
	ln -s $(ROOT_DIR)cake_lsr/cake_lpr ~/bin/cake_lsr
	ln -s $(ROOT_DIR)drat-trim/lrat-check ~/bin/lrat-check
	ln -s $(HOME)/.cargo/bin/veripb ~/bin/veripb
